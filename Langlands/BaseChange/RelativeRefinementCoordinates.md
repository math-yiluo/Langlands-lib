# Coordinates for a parabolic inside a product Levi

For an arbitrary complex representation of a standard Levi over a finite
extension \(F\) of \(\mathbf Q_p\) with supplied local-field topological
data, `relativeInductionJacquetEquiv` identifies two composites along a
supplied block refinement. One uses unnormalized relative induction
after relative Jacquet restriction; the other uses normalized refined
induction after normalized refined Jacquet restriction. The representation
need not be supplied as smooth. The field and complex carrier universes
are independent.

The parabolic and projection comparisons in `RelativeCuspidalInduction`
identify the relative parabolic in the coarse Levi with the product of the
block parabolics. The relative section agrees with inclusion of the nested
diagonal blocks because the two embeddings into the full matrix group
agree.

The kernel comparison identifies the relative radical with the product of
the block radicals. `relativeJacquetRelations_eq` applies the identification
to the generators of both coinvariant relation submodules.

The resulting quotient equivalence preserves representatives of ambient
vectors. On each representative, `refinedJacquetMk_levi` cancels the
inverse half-modulus in Jacquet with the half-modulus in induction.
Transporting section values by the quotient equivalence and using the
parabolic equality gives `relativeInductionJacquetEquiv`. Its evaluation
identity composes the pointwise formula for coefficient transport with the
formula for relabeling the inducing subgroup.

These comparisons use the ordered refinement coordinates of
`GeneralLinear.BlockShape` for the normalized parabolic functors of
Bernstein–Zelevinsky, *Induced representations of reductive p-adic
groups I* (1977), §§1.7–1.8 and 2.3 (printed pp. 443–444 and 446).
They identify the ordinary composite, without an asserted comparison
of twisting operators.
