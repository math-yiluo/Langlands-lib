# Geometric dual points in finite splitting coordinates

Fix a field $K$ between $F$ and its algebraic closure, and a commutative
$F$-group scheme $T$ that becomes a split torus over $K$. Let
$D=X_*(T_K)$ and $\widehat T$ be the analytic dual built using the
geometric cocharacter lattice. For $a\in\widehat T$, `coord` evaluates
$a$ on the extension of $\nu\in D$ to the algebraic closure. `readDual`
records the same character of $D$ with additively written target.

[Extension of cocharacters](../../GroupScheme/Torus/CocharacterFieldTransport.md)
is bijective here. `writeDual` uses its inverse to reconstruct the dual
point. In particular `coord_writeDual` recovers each prescribed value,
`coord_ext` detects equality, and `continuous_iff_coord` tests continuity
of maps into the dual by these coordinates. The latter follows from the
induced topology on the dual and the product topology on the space of
coordinate functions.

Suppose $p:W\to\operatorname{Gal}(\bar F/F)$ restricts on $K$ to
$q:W\to\operatorname{Gal}(K/F)$. Equivariance of extension gives
$$
 (p(w)\cdot a)(\nu)=a(q(w)^{-1}\nu).
$$
Thus $\ker q$ acts trivially. For an ordinary cocycle $z$ over $p$,
`finiteValues` gives its values as linear forms on $D$ in the
[finite lattice representation](FiniteTensorPoints.md). `finiteValues_mul`
uses the displayed action formula to transport the cocycle law.
