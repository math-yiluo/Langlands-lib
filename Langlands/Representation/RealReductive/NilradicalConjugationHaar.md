# Haar measure of the nilradical under conjugation by `Z_G(A)`

The module `Langlands.Representation.RealReductive.NilradicalConjugationHaar` computes how
conjugation `n ↦ z n z⁻¹` by an element `z` of the Levi subgroup `Z_G(A)` (`P.leviSubgroup`) of a
parabolic pair `P = M A N` of a linear real reductive group changes a Haar measure `dn` of the
nilradical subgroup `N` (`P.nilradicalSubgroup`):

- `ParabolicPair.integral_nilradicalConj`: for every Haar measure `μN` of `N`, every
  `z ∈ Z_G(A)` and every function `f` on `N` with values in a real normed space,
  `∫_N f(z n z⁻¹) dn = |det Ad(z)|_𝔫|⁻¹ ∫_N f(n) dn`, with
  `|det Ad(z)|_𝔫| = P.nilradicalModulus z`;
- `ParabolicPair.integral_nilradicalConj_of_mem_zeroLeviSubgroup`: for `z ∈ M = ⁰Z_G(A)`
  (`P.zeroLeviSubgroup`), `∫_N f(z n z⁻¹) dn = ∫_N f(n) dn`;
- `ParabolicPair.integral_nilradicalConj_splitPartExp`: for `a = exp H` with `H ∈ 𝔞`,
  `∫_N f(a n a⁻¹) dn = e^{-2ρ(H)} ∫_N f(n) dn`.

These are the standard facts that the modulus of conjugation by `m ∈ M` on `N` is `1` and that
the modulus of conjugation by `exp H` is `e^{2ρ(H)}`. They are used for the constant term
`∫_N f(n m a) dn` when a derivative in the `M`- or `A`-direction is moved past the `N`-integral.

## Auxiliary declarations

- `conj_mem_nilradicalSubgroup`: `Z_G(A)` normalizes `N`.
- `nilradicalConj z : N ≃ₜ* N`, the conjugation by `z ∈ Z_G(A)` as an isomorphism of topological
  groups, with `coe_nilradicalConj`.
- `nilradicalToContractUnits`, `isEmbedding_nilradicalToContractUnits`,
  `surjective_nilradicalToContractUnits` and `nilradicalUnitsEquiv : N ≃ₜ* N_q`: the embedding
  `R.toUnits` identifies `N` with the closed subgroup `N_q = P.contractUnits` of `𝔸ˣ`.
- `toUnits_mem_normalizer_contractUnits`: `R.toUnits z` normalizes `N_q` for `z ∈ Z_G(A)`.
- `abs_det_normalizerAdjoint`: for `z ∈ ⁰Z_G(A)` the determinant of the adjoint action of
  `R.toUnits z` on the Lie algebra of `N_q` has absolute value `1`.
- `nilradicalConj_eq_transport`: `nilradicalConj z` is the transport through
  `nilradicalUnitsEquiv` of conjugation by `R.toUnits z` on `N_q`.
- `nilradicalModulus z`: the absolute value of the determinant of the adjoint action of
  `R.toUnits z` on the Lie algebra `𝔫` of `N_q`; `nilradicalModulus_of_mem_zeroLeviSubgroup`
  (it is `1` on `⁰Z_G(A)`) and `nilradicalModulus_splitPartExp` (it is `e^{2ρ(H)}` at `exp H`).
- `isClosed_nilradicalSubgroup`: `N` is closed in `G`.

## Proof

The Lie algebra of the closed subgroup `N_q` of `𝔸ˣ` is the nilradical `𝔫 = P.nilradical`
(`P.lieSubmodule_contractUnits`). By `IsExpLieAlgebra.mulEquivHaarChar_normalizerConj`, the
Haar character of conjugation by an element `u` normalizing `N_q` is `|det (Ad u)|_𝔫|`. The Haar
character is invariant under transport by an isomorphism of topological groups
(`Langlands.Aubert.General.mulEquivHaarChar_trans_symm`), so by `nilradicalConj_eq_transport`
the Haar character `c` of `φ = nilradicalConj z` on `N` is `nilradicalModulus z`. Then
`mulEquivHaarChar_smul_map` gives `c • μN.map φ = μN`, so `μN.map φ = c⁻¹ • μN`, and the change of
variables for the measurable embedding `φ` gives `integral_nilradicalConj`. The instances it needs
on `N` (local compactness, second countability and pseudo-metrizability) come from `N` being closed
in `G` and homeomorphic to the vector space `𝔫` through `P.nilradicalExpHomeomorph`.

For `z ∈ ⁰Z_G(A)`, the adjoint action of `z` on `𝔫` is `P.nilradicalAd z`, whose determinant
`P.nilradicalDet z` squares to `1` (`nilradicalDet_sq_eq_one`), so `nilradicalModulus z = 1`. For
`z = exp H`, the determinant is `e^{2ρ(H)}` by `det_unitConjugation_nilradical`, since `exp H` acts
on each root space of `𝔫` by the exponential of the root.
