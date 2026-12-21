# Splitting in geometric summands of a proper direct image

In the proof of Theorem 7.3.1 on printed p. 115 of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, an occurrence in perverse degree
`n` gives a direct factor of the complex with shift `-n`. Proposition
7.2.3 on p. 114 also requires keeping track of a character. This derived
statement isolates the splitting needed for either application.

Let `f` be proper between separated finite type schemes over a finite
field of characteristic different from `ℓ`. Let `D` be the direct
image of the unshifted constant complex on the source. Assume arithmetic
purity of that constant complex of weight zero for the given embedding
and `FilteredPerverseCohomology` for `D`. The latter is the weight
filtration hypothesis of `FilteredWeightBounds`. Then `D` is
arithmetically pure and graded pure of weight zero.

Write `A` for the pullback of `D` to the geometric base. For any retract
`B` of `A`, the connecting morphisms of the successive perverse
truncations of `B` vanish. In addition, assume `SplitPerverseDegrees`
on `A`. This means that for every subobject of a perverse cohomology
object of `A` and every simple quotient of that subobject, both the
inclusion and the quotient map split in the geometric heart. Under this
hypothesis, every simple subquotient `T` of perverse degree `n` of `B`
gives a retract `T[-n]` of `B`, as required by `GeometricFactorSplitting`.

The projector onto `B` can be chosen over the algebraic closure. No
arithmetic splitting or compatibility of a chosen decomposition with
Frobenius is asserted. Semisimplicity in the heart remains a separate
hypothesis from the splitting of the complex.
