# Localization at a finite Galois level

Let $E/F$ be a finite Galois splitting field in the fixed algebraic closure,
$G=\operatorname{Gal}(E/F)$, and $P_p(g)$ the conjugate projections of
`AdelicTorusPoints`. This module proves the finite-level arguments for the
three localization properties. For a cocycle $b$ of $G$ with values in
$T(E\otimes_F\mathbb A_F)$, `loc` is the local cocycle
$z_p(\tau)=P_p(1)b(d_p(\tau))$. Projecting the cocycle law gives
$$P_p(1)b(d_p(\tau)g)=z_p(\tau)\,\tau(P_p(1)b(g)).$$
Taking $g=d_p(\sigma)$ proves the local cocycle law.

Finiteness of $G$ gives integrality of $P_v(1)b(g)$ for every $g$
simultaneously at almost every finite place. Removing also the ramified
places, `unramified_trivial` supplies integral local trivializations
(`loc_eventually_trivial`). If every local cocycle is a coboundary,
choose witnesses $t_p$ with $z_p(\tau)=t_p(\tau t_p)^{-1}$, taking integral
ones wherever available. The projected cocycle law shows that
$$f_p(g)=(P_p(1)b(g))^{-1}t_p$$
is equivariant. It is integral almost everywhere, so `proj_glue` gives a
point $t$ with these projections. Projecting and cancelling shows
$b(g)=t(gt)^{-1}$ by `proj_ext` (`fin_injective`).

Conversely `fin_surjective` starts with local cocycles $z_p$ constant on
fibers of $d_p$ and identically one at almost every finite place. Choose
representatives of the right cosets of the image of $d_p$, taking $1$ for
the subgroup itself. Set $f_p(d_p(\tau)r)=z_p(\tau)$ for each representative
$r$. The fiber hypothesis gives well-defined values and the cocycle law gives
$f_p(d_p(\tau)g)=z_p(\tau)\,\tau f_p(g)$ (`on_cosets`). For each $h\in G$,
interpolate the equivariant values $f_p(g)^{-1}f_p(gh)$, which are one at
almost every finite place. They give a point $b(h)$. Cancelling the middle
factors at every projection proves the cocycle law by joint injectivity.
Evaluating at $g=1$ and $h=d_p(\tau)$ recovers $z_p(\tau)$.
