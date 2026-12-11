# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A lower bound for bootstrap percolation in direct products of graphs

## Original statement

    For a graph $X$, let $m(X,r)$ be the minimum size of a nonempty set of initially infected vertices that eventually infects all of $X$. In each round, infected vertices stay infected and every vertex with at least $r$ infected neighbors becomes infected.
    
    The direct product $G\times H$ has vertex set $V(G)\times V(H)$. Two vertices $(g,h)$ and $(g',h')$ are adjacent exactly when $gg'\in E(G)$ and $hh'\in E(H)$.
    
    For every pair of finite nonempty simple graphs $G,H$ and every integer $r\ge 2$, is it true that
    $$
    \min\{m(G,r),m(H,r)\}\le m(G\times H,r)?
    $$

## Source or original work

    Boštjan Brešar, Jaka Hedžet, and Rebekah Herrman, March 2024 preprint on bootstrap percolation and the three-vertex path hull number in direct products of graphs, Section Six, Problem Four, on page nineteen. The definitions are in Section Two on page three.

## Definitions and assumptions

    Both graphs may be disconnected and may have any minimum degree. The same integer threshold $r\ge 2$ is used for both factors and their product.
