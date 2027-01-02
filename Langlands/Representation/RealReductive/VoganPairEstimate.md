# A compact type bound for pair modules

For a real reductive group `R`, let `X` be a nonzero module for its
Harish-Chandra pair. Suppose the enveloping center acts by a character
with a Harish-Chandra parameter on a split Cartan that is imaginary on
the derived part (`ImaginaryOnDerived`). Then
`VoganLieResolution.exists_compactType_of_character` gives a compact type
in universe zero occurring in `X` whose **whole space** satisfies
`MeetsGradingBound`. The estimate applies to algebraic pair modules,
including ones without a given Hilbert realization.

The construction `pairUnitaryForm` uses an inner product preserved by
the maximal compact subgroup. For a curve through the identity with
tangent $Y$, differentiate the equality
$\langle x,\rho(g)y\rangle=\langle\rho(g^{-1})x,y\rangle$.
The pair compatibility axiom applies to scalar coefficients, so on the
right one differentiates the conjugate coefficient using the inverse
curve with tangent $-Y$. Uniqueness of the derivative gives skew
adjointness. Compact conjugation fixes these tangents. The adjoint
identity with conjugation defines a complex subspace of the compact Lie
algebra, hence holds everywhere by the tangent spanning lemma.

Apply `compact_isUnitarizable` to choose the inner product. The preceding
construction, compact local finiteness and the symmetric weight basis
of a compact flag give the inputs to
`SymmetricWeightBasis.exists_gradingBound`. The nonzero stable subspace
it supplies yields the required type by `exists_compactType_of_gradingBound`.

This is an internal deduction for comparing the two decompositions in
Vogan, *Representations of Real Reductive Lie Groups* (1981), Theorem
6.6.15, printed pp. 420–421. Its use is to detect small compact types
in Levi modules obtained from nilradical homology, where only invariance
under the compact group is available for this argument.
