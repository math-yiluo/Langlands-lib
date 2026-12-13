# Finite operator orbits of compact-finite distributions

`HasFiniteOperatorOrbits` records finite generation of the two compact
translation spans of an operator and membership of its right translates
in the distribution algebra. `hasFiniteOperatorOrbits_of_mem` proves this
property for every element of that algebra. Its right orbit span contains
the operator, lies in the algebra and is stable under further right
translations.

The proof uses the generators in `KFiniteDistributionAlgebra`. For an
enveloping operator $u$, write $\tau(k)u=v_k\tau(k)$. The operators $v_k$
lie in a fixed finite-dimensional space. On Lie algebra generators this
follows from `rightTranslateTest_mul_envelopingTestAction_ι` and finite
dimensionality of the Lie algebra. For sums and products take the sum and
product of the corresponding subspaces.

For $u$ times a density operator, the left orbit therefore lies in the
product of this space with the left density orbit span. The right orbit is
obtained by applying left multiplication by $u$ to the right density orbit.
`CompactDensityOrbit` supplies both finite generation results and right
translate membership. Transport through an automorphism preserving $K$
reindexes the compact translation parameters. Finally the property passes
to sums and scalar multiples and to products in the algebra, since left
translation acts on the first factor and right translation on the second.
