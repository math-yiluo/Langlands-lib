# Integral trivializations at unramified places

This module applies `integral_coboundary` from `AdelicTorusUnits` to the subgroup `integral` of
`AdelicTorusPoints`. Fix a finite place $v$, its chosen extension $w$ to
$E$, and a torus split by $E$. The map `resDec` restricts the local Galois
group to $E_w$ via the chosen embedding. It is surjective by normal
restriction. `decMap_resDec` identifies its composite with the decomposition
map into $\operatorname{Gal}(E/F)$ with $d_v$, by checking on elements of
$E$. On valuation units the inclusion into the algebraic closure intertwines
restriction with the local action. Tensoring with the cocharacter lattice
acted on through the decomposition map gives the same compatibility for
`intEval` by `eval_act`.

`unramified_trivial` assumes ramification index one and a local cocycle
$z$ with integral values constant on the fibers of $d_v$. Lift its values
to the tensor of valuation units with the lattice, choosing a section of
`resDec`. The factorization shows that the chosen lifts recover $z$ after
restriction. Injectivity and equivariance of `intEval` give the additive
cocycle law on $\operatorname{Gal}(E_w/F_v)$. The splitting gives a free
lattice, so `integral_coboundary` provides an additive witness $t$ with
values $\sigma t-t$. The inverse of its evaluated point is the integral
witness $x$ with $z(\tau)=x(\tau x)^{-1}$.

`eventually_unramified` follows by projecting the finite set of places
of $E$ with ramification index different from one to places of $F$.

The decomposition and evaluation arguments work in a common arbitrary universe for the two number fields. The degree-two version is given separately by `unramified_two` in `ToralUnramified`.
