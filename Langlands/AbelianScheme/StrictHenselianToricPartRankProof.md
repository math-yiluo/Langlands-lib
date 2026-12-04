# The rank form of the inclusion of the toric part

`strictHenselianToricPartRank` proves `StrictHenselianToricPartRankStatement` at every
universe `u`. Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`,
`A` an abelian variety over `L` with Néron model `N`, `ℓ` a prime invertible in `W`, and
`t : 𝔾_m^μ ⟶ N_k` a homomorphism from the split torus of rank `μ` to the geometric special
fibre `N_k` (`k` the algebraic closure of the residue field) whose underlying morphism is a
monomorphism. Let `V` be the fixed part of the rational `ℓ`-adic Tate module of `A` under
monodromy and `I_U = ⨆ g, range (ρ g - 1)` its augmentation submodule. Then
`μ ≤ dim_ℚ_ℓ (V ⊓ I_U)`. This is the rank form of the inclusion (2.4.6) of Grothendieck,
*Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, Théorème 2.4 a); the Markdown page of
`StrictHenselianToricPartRankStatement` explains how the statement follows from the source.

## Proof

The proof is one application of an implication to its proved premise.

- `strictHenselianToricPartRankReduction` (module
  `Langlands.AbelianScheme.StrictHenselianToricPartRankReduction`) proves
  `StrictHenselianToricKernelAugmentationStatement → StrictHenselianToricPartRankStatement`
  at the same universe. For the given data it sends the rational Tate module of `𝔾_m^μ`
  injectively into `V ⊓ I_U` by `w ↦ sp⁻¹ (V_ℓ(t) w)`, where `sp` is the specialization
  isomorphism from `V` to the rational Tate module of `N_k`, and uses that the rational Tate
  module of `𝔾_m^μ` contains `μ` linearly independent vectors.
- `strictHenselianToricKernelAugmentation` (module
  `Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationProof`) proves the premise:
  every vector `sp⁻¹ (V_ℓ(t) w)` lies in `I_U`. It is the pinned form of (2.4.6), deduced from
  the vanishing of the polarized Weil pairing between these vectors and the fixed part
  (SGA 7 I, Exposé IX, 2.5).
