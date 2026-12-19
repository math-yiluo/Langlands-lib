# Geometric vanishing for arithmetic morphisms

`Langlands.Geometry.Perverse.arithmeticVanishing` proves
`ArithmeticVanishingStatement`. Write $p:\bar X\to X$ for the geometric
fibre projection, $R$ for Weil realization and $U$ for the functor
forgetting the Weil structure.

The first step, `geometricRealizationIso`, compares $UR$ with $p^*$.
The isomorphism `derivedExactForgetCommIso` lets us change coefficients
to condensed modules before forgetting the Weil structure. In that
model `finiteBaseNativeDescentComparison` identifies realization with
the derived functor of geometric fibre descent. Composing descent
with the forgetful functor on sheaves gives the exact pullback along
$p$. The composition isomorphism for derived functors of exact functors
and the comparison with left derived pullback identify the result with
the ambient derived pullback. This restricts to `pull` on bounded
constructible complexes by the defining lift of that functor.

Naturality gives the comparison on morphisms. Both the coefficient
equivalence and the inclusion of the constructible subcategory are
fully faithful, so each preserves and reflects zero morphisms.
Consequently $p^*f=0$ if and only if $U(Rf)=0$.

For $f:K\to M[i]$, postcompose $Rf$ with the shift comparison
$R(M[i])\simeq (RM)[i]$. The arithmetic weight hypotheses on $K,M$
give the Weil bounds on $RK,RM$ by definition. When $v<w+i$,
`weilVanishing` makes the composite zero after applying $U$.
Cancelling the image of the shift isomorphism and applying the
criterion just proved gives $p^*f=0$.
