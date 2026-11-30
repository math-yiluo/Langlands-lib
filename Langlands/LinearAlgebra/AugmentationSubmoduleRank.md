# Dimension of the augmentation submodule: averaging and nondegenerate invariant forms

The module `Langlands.LinearAlgebra.AugmentationSubmoduleRank` (namespace
`Langlands.LinearAlgebra`) proves three elementary facts about the fixed vectors and the
augmentation submodule of a linear group action. It imports only Mathlib and contains no
geometry.

## Setting

`K` is a field, `M` a `K`-module, `G` a group and `ρ : G →* (M ≃ₗ[K] M)` a linear action.
Write

- `V = ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)` for the vectors fixed by every `ρ g`;
- `I = ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)` for the augmentation submodule, spanned
  by the vectors `ρ g x - x`.

For a subgroup `H`, `I_H = ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1)` is the
augmentation submodule of the restricted action. All statements are written with these
literal infima and suprema, the form used by
`Langlands.AbelianScheme.StrictHenselianOrthogonalityRankStatement`.

## Statement

`FixedAugmentationAveragingStatement` (a `Prop`, universe `u` for `K`, `M` and `G`): for every
field `K`, `K`-module `M`, group `G`, linear action `ρ`, and normal subgroup `H` of finite
index such that `(H.index : K) ≠ 0`, the inclusion `V ⊓ I ≤ I_H` holds. The theorem
`fixedAugmentationAveragingStatement_true` proves it from
`fixed_inf_augmentation_le_augmentation_of_normal`.

## Results and proofs

- `apply_mem_augmentation_of_normal`: if `H` is normal, then `ρ g` maps `I_H` into itself
  for every `g : G`. Proof: by `Submodule.iSup_induction` it suffices to treat
  `z = ρ h x - x`, and `ρ g z = ρ (g h g⁻¹) (ρ g x) - ρ g x` with `g h g⁻¹ ∈ H`.
- `fixed_inf_augmentation_le_augmentation_of_normal` (averaging): if `H` is normal of finite
  index and `(H.index : K) ≠ 0`, then `V ⊓ I ≤ I_H`. Proof: let
  `e = ∑ q : G ⧸ H, ρ q.out` be the sum over a set of coset representatives (`Quotient.out`).
  1. For every `g` and `y`, `e (ρ g y) - e y ∈ I_H`. Reindex the second sum by
     `q ↦ q * ḡ` (`Equiv.sum_comp`). Termwise, with `a = q.out` and `b = (q * ḡ).out`, the
     element `b⁻¹ * (a * g)` lies in `H` (`QuotientGroup.eq`), so
     `ρ a (ρ g y) - ρ b y = ρ b (ρ (b⁻¹ * (a * g)) y - y)`. This lies in `I_H` by the
     previous result.
  2. Hence `e` maps `I` into `I_H`, by induction on the supremum.
  3. On `V`, `e` is multiplication by the number of cosets, which is `H.index`
     (`Subgroup.index_eq_card`).
  For `x ∈ V ⊓ I`, therefore, `H.index • x = e x ∈ I_H`. Dividing by the index gives
  `x ∈ I_H`.
- `fixed_inf_augmentation_le_augmentation_comp`: the same conclusion for the action of a
  group `H` through a homomorphism `φ : H →* G` whose range is normal of finite index
  invertible in `K`. The target is `⨆ h : H, LinearMap.range ((ρ (φ h)).toLinearMap - 1)`.
  Proof: apply the previous result to `φ.range`. Each `range (ρ h - 1)` with `h = φ h'` is a
  term of the target supremum.
- `finrank_augmentation_add_finrank_fixed`: let `M` be finite-dimensional and
  `β : M →ₗ[K] M →ₗ[K] K` a bilinear form with `β (ρ g x) (ρ g y) = β x y` for all `g`, `x`,
  `y`. Assume `β` is nondegenerate on the right: `y = 0` whenever `β x y = 0` for all `x`.
  Then `finrank I + finrank V = finrank M`. Proof: let `Φ : M → Dual K I` send `y` to
  `z ↦ β z y`, that is `I.subtype.dualMap ∘ₗ β.flip`.
  - `Φ` is surjective. The map `β.flip` is injective, hence surjective since
    `finrank (Dual K M) = finrank M` (`Subspace.dual_finrank_eq`). Restriction of linear
    forms to `I` is surjective (`LinearMap.dualMap_surjective_of_injective`).
  - `ker Φ = V`. If `y ∈ V`, then `β (ρ g x - x) y = β (ρ g x) (ρ g y) - β x y = 0`, and
    induction on the supremum extends this to all of `I`. Conversely, if `β z y = 0` for all
    `z ∈ I`, take `z = ρ g⁻¹ x - x`. Invariance gives `β (ρ g⁻¹ x) y = β x (ρ g y)`, so
    `β x (ρ g y - y) = 0` for all `x`, and right nondegeneracy gives `ρ g y = y`.
  Rank–nullity for `Φ` gives the result.
- `finrank_inf_add_finrank_le_of_vanishing`: for submodules `V` and `I` of `M` with `V`
  finite-dimensional, and a surjective linear map `π : V → E` vanishing on every `v` whose
  image in `M` lies in `I`, `finrank (V ⊓ I) + finrank E ≤ finrank V`. Proof: the inclusion
  `V ⊓ I → V` lands injectively in `ker π`. Rank–nullity for `π`, whose range is `E`, gives
  `finrank E + finrank (ker π) = finrank V`.
- `finrank_fixed_inf_augmentation_add_finrank_le_of_vanishing`: the previous result for the
  fixed vectors `V` and augmentation submodule `I` of `ρ`, with `M` finite-dimensional.

## Origin and use

The three facts are standard linear algebra with no literature source of their own. They
are the linear-algebra steps in a proof of the rank inequality of Grothendieck's
orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4), stated as
`Langlands.AbelianScheme.StrictHenselianOrthogonalityRankStatement`. There `M` is the rational
`ℓ`-adic Tate module of an abelian variety `A` over the fraction field `L` of a strictly
Henselian discrete valuation ring, and `G` is the monodromy group. The steps are:

- Averaging compares `L` with a finite Galois extension `L₁` over which `A` acquires
  semiabelian reduction. Its fundamental group maps onto a normal subgroup of finite index,
  and the index is invertible in the characteristic-zero field `ℚ_ℓ`.
- The dimension formula, applied to a nondegenerate invariant form such as the Weil pairing
  of a polarization, gives `dim I = dim M - dim V`. This is the count used when the
  reduction is semiabelian, where `I` has the dimension of the toric part
  (SGA 7 I, Exposé IX, 2.4 and (2.5.2)).
- The rank–nullity bound turns an inclusion of `V ⊓ I` in the kernel of a surjection onto
  the rational Tate module of the abelian quotient, of dimension `2a`, into
  `2a + dim (V ⊓ I) ≤ dim V`.

This module itself constructs no Tate module, form or map.
