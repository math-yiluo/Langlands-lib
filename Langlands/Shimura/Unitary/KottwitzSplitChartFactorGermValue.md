# The germ value for self-dual measures on one factor of a split chart

Let `C : SplitChartCyclicFactor D q e` be continuous cyclic coordinates on the factor
`R = K_w ⊗[ℚ_p] L` of a split chart, with field factor `L'` and cyclic generator `τ = C.frobenius`
of `L'` over `K_w`. This `τ` is the automorphism of `L'` induced by one full cycle of the tensor
Frobenius. In general it is not the relative arithmetic Frobenius of `L'` over `K_w`.
Let `y ∈ GL_{r+1}(K_w)` be semisimple and let `z ∈ GL_{r+1}(R)` have cyclic norm `y`. Let `O[y]` be
the commutant of `y` and `S[z]` the fixed algebra of the ordered product `ẑ` of `z` (module
`KottwitzSplitChartFieldSliceIntegral`); `C_y = factorCommutant q y` and
`C'_z = factorTwistedCommutant D q z` are the commutant and twisted commutant of the statement
module `KottwitzSplitChartFactorSingularStatement`.

## Main declarations

- `factorCommutantUnitHaar ψ y`: the unit Haar measure of the self-dual measure of
  `factorCommutantTraceForm` for a character `ψ` of `ℚ_p`, carried to `O[y]ˣ`.
- `factorTwistedCommutantUnitHaar ψ z`: the unit Haar measure of the self-dual measure of
  `factorTwistedCommutantTraceForm`, carried to `S[z]ˣ` by the zeroth cyclic coordinate
  (`factorTwistedCommutantFieldEquiv`).
- Local instances `fieldFixedAlgebra_isTopologicalRing₃`, `commutant_isTopologicalRing₃`.
- `germ_value_selfDual_of_factors`: the germ value below, given a decomposition
  `e_A : O[y] ≅ ∏ M_{d_i}(K_i)` of the commutant and a norm conjugator `a` of `ẑ`.
- `germ_value_selfDual` (**the germ value for self-dual measures**): assume the product elliptic
  germ identity (`ProductInnerFormEllipticGermIdentityStatement`) and the power shift test
  transfer (`PowerShiftTestTransferStatement`). If Schwartz–Bruhat functions `b_A` on `O[y]` and
  `b_B` on `S[z]` have equal orbital integrals, for the measures `factorCommutantUnitHaar ψ y` and
  `factorTwistedCommutantUnitHaar ψ z`, at matched slice points near the identity (in the sense of
  the conclusion of `exists_sliceOrbitalMatching`), then
  `b_A(0) = (-1)^{len(C_y) - len(C'_z)} b_B(0)`, where `len` is the length of an algebra as a module
  over itself.

## Proofs

`germ_value_selfDual`: since `z` has cyclic norm `y`, the ordered product `ẑ` is norm associated
with `y` through some `a` (`isNormAssociated_orderedProduct_iff`), and `O[y] ≅ ∏ M_{d_i}(K_i)` over
finite extensions `K_i` of `K_w` (`exists_centralizer_matrixProduct`); then
`germ_value_selfDual_of_factors` applies.

`germ_value_selfDual_of_factors`:

1. *Factors.* `A_i = M_{d_i}(K_i)`, and `S[z]` is the product of the paired factors
   `B_i = TwistedFixedFactor ...` of reduced degree `d_i` (module `CyclicFixedAlgebraFactors`),
   with Wedderburn decompositions `B_i ≅ M_{m_i}(D_i)`
   (`IsSimpleRing.exists_algEquiv_matrix_divisionRing`).
2. *Measures.* The matrix trace on `O[y]` is `∑ Tr_{K_i/K_w}(c_i · Trd)` (`commutantTrace_eq_sum`)
   and `[L' : K_w]⁻¹ Tr_{L'/K_w} ∘ tr` on `S[z]` is the same sum with the same nonzero constants
   (`twistedFixedTrace_eq_sum`, `commutantFactorConstant_ne_zero`). Hence
   `factorCommutant_selfDual_eq_pi` and `factorTwistedCommutant_selfDual_eq_pi` turn the two unit
   measures into products of reduced-trace unit Haar measures for the same characters
   `t ↦ ψ(Tr_{K_i/ℚ_p}(c_i t))`.
3. *Tori.* Common subfields `T_i` of degree `d_i` over `K_i`
   (`exists_common_subfield_twistedFixedFactor`), the element `κ ∈ ∏ T_i` giving `y` and the norm
   of `ẑ` (`exists_torus_norm_element`), and the conjugator `g` of the two embeddings of `∏ T_i`
   (`exists_conj_commonSubfield`) supply the data of `germ_value_of_sliceOrbitalMatching` (module
   `KottwitzSplitChartSliceGerm`).
4. *Regularity and convergence.* The neighbourhood of the power shift test transfer gives, through
   `eventually_isRegularSemisimple_powerShift`, regularity of `u_A y` at power-shifted slice points
   of regular torus elements near zero, and `orbitalIntegralConverges_of_powerShift` gives
   convergence there (module `CommutantTorusSlices`).
5. *Signs.* `germ_value_of_sliceOrbitalMatching` gives `b_A(0) = ∏ (-1)^{d_i - m_i} b_B(0)`, and
   `length_toNat_eq_sum` (module `MatrixRingLength`) computes `len(C_y) = ∑ d_i` and
   `len(C'_z) = ∑ m_i` through `C_y ≅ O[y] ≅ ∏ M_{d_i}(K_i)` and `C'_z ≅ S[z] ≅ ∏ M_{m_i}(D_i)`.

## Origin

The comparison of the values at the identity of matched functions on a group and its inner form,
with the Kottwitz sign `(-1)^{len(C_y) - len(C'_z)}` (the difference of the split ranks), as in
J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §3, Lemmas 3.4–3.7.
