# Restriction on the middle heart

For an open immersion $j:U\hookrightarrow X$ with $X$ of finite type over
a finite field or its algebraic closure, fix a prime $\ell$ different from
the characteristic. `OpenHeartStatement` asserts that the middle hearts of
`Basic` on $X$ and $U$ admit abelian category structures and that derived
pullback carries the first heart into the second.

`restrictHeart` acts by this pullback on objects and morphisms.
`HasFullAdjoints` asserts that it has a left adjoint with invertible unit
and a right adjoint with invertible counit. These are the fully faithful
perverse extension functors. The statement specifies them by adjunction.

The formulation comes from the heart version of the open and closed
decomposition. One expects the two adjoints by taking zeroth perverse
cohomology after extension by zero and after derived direct image,
respectively. Their comparison is the map used in intermediate extension.
