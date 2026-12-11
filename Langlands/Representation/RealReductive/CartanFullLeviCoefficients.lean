import Langlands.Representation.RealReductive.CartanFullLeviWeyl
import Langlands.Representation.RealReductive.CartanLeviOccurrenceGeometry

/-! # Transport of character coefficients between the Levi Cartans -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥
local notation "B₀" => P.zeroLeviCartan hLie 𝔥
local notation "S" => P.fullLeviPositiveSystem Φ
local notation "S₀" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "E" => P.leviCartanCoverEquiv h𝔥 hSplit hLie Φ
local notation "e" => P.leviZeroSliceEquiv

private theorem leviWeylNumerator_eq (Θ : (L).zeroGroup → ℂ) (x : (L).rhoCover B S) :
    (L).weylDenominator B S x * Θ x.val.1 =
      (M).weylDenominator B₀ S₀ (E x) * Θ ((e).symm (E x).val.1) := by
  rw [P.leviWeylDenominator_eq h𝔥 hSplit hLie Φ x]
  have he : ((E x).val.1 : (M).zeroGroup) = e (x.val.1 : (L).zeroGroup) := rfl
  rw [he, ContinuousMulEquiv.symm_apply_apply]

/-- Character coefficients agree after reindexing characters by the cover equivalence. -/
theorem isRhoCoverCoefficient_zeroLevi_of_fullLevi (Θ : (L).zeroGroup → ℂ)
    (ψ : (M).rhoCover B₀ S₀ →* ℂˣ) (b : ℂ)
    (hb : (L).IsRhoCoverCoefficient B S Θ (ψ.comp (E).toMulEquiv.toMonoidHom) b) :
    (M).IsRhoCoverCoefficient B₀ S₀ (Θ ∘ (e).symm) ψ b := by
  obtain ⟨s, a, hn, hcont, hsum⟩ := hb
  let F : ((L).rhoCover B S →* ℂˣ) ≃ ((M).rhoCover B₀ S₀ →* ℂˣ) :=
    (E).toMulEquiv.monoidHomCongrLeftEquiv
  have hF : F.symm ψ = ψ.comp (E).toMulEquiv.toMonoidHom := rfl
  refine ⟨s.image F, a ∘ F.symm, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp hm
    apply hn
    rwa [← hF, ← he, F.symm_apply_apply]
  · intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
    exact (hcont γ' hγ').comp (E).symm.continuous
  · intro x hx
    obtain ⟨y, rfl⟩ := (E).surjective x
    have hs := hsum y ((P.leviCartanCoverEquiv_mem_regular_iff h𝔥 hSplit hLie Φ y).mp hx)
    rw [P.leviWeylNumerator_eq h𝔥 hSplit hLie Θ] at hs
    rw [Finset.sum_image F.injective.injOn]
    change (M).weylDenominator B₀ S₀ (E y) * Θ ((e).symm (E y).val.1) =
      b * (ψ (E y) : ℂ) + ∑ x ∈ s, a (F.symm (F x)) * ((F x) (E y) : ℂ)
    simp only [Equiv.symm_apply_apply]
    have hFapply (γ : (L).rhoCover B S →* ℂˣ) : (F γ) (E y) = γ y :=
      congrArg γ ((E).symm_apply_apply y)
    simp only [hFapply]
    exact hs

variable (hL : P.leviGroup.IsInnerType) (hM : P.zeroLevi.IsInnerType) (hI : R.IsInnerType)
  (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)

local notation "hB" => And.left (P.leviCartan_isElliptic h𝔥 hSplit)
local notation "hB₀" => IsCompactCartan.isThetaStableCartan M
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "t" => RealReductiveGroup.normalizerTransport L hL hB
local notation "t₀" => RealReductiveGroup.normalizerTransport M hM hB₀
local notation "eN" => P.leviCartanNormalizerEquiv h𝔥 hSplit hLie
local notation "W" => P.leviCartanWeylGroupEquiv h𝔥 hSplit hLie

include hL hM hI hΦ in
/-- A negative stabilizer of the pulled-back character maps to a negative
stabilizer on the compact Levi cover. -/
theorem hasNegativeImaginaryStabilizer_zeroLevi_of_fullLevi (ψ : (M).rhoCover B₀ S₀ →* ℂˣ)
    (hNeg : (L).HasNegativeImaginaryStabilizer B S (ψ.comp (E).toMulEquiv.toMonoidHom)) :
    (M).HasNegativeImaginaryStabilizer B₀ S₀ ψ := by
  obtain ⟨n, Q, hQ, hSign, hψ⟩ := hNeg
  let hS := P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ
  let hS₀ := P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
  have hQ₀ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hM hB₀ (eN n) S₀ _).mpr rfl
  refine ⟨eN n, _, hQ₀, ?_, ?_⟩
  · rw [← P.leviImaginarySignature_eq h𝔥 hSplit hLie hL hM hI hΦ,
      ← (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hL hB n S Q).mp hQ]
    exact hSign
  · intro x
    obtain ⟨y, rfl⟩ := (E).surjective x
    have hy := hψ y
    rw [rhoCoverWeylTranslate_eq hL hB hS n hQ] at hy
    rw [rhoCoverWeylTranslate_eq hM hB₀ hS₀ (eN n) hQ₀,
      ← P.leviCartanCoverEquiv_rhoCoverWeylHom h𝔥 hSplit hLie hL hM hI hΦ]
    exact hy

include hL hM hI hΦ in
/-- The signed expansion transports by the cover equivalence and the matching
Weyl group equivalence. -/
theorem isWeylAlternatingExpansion_zeroLevi_of_fullLevi (Θ : (L).zeroGroup → ℂ)
    (ψ : (L).rhoCover B S →* ℂˣ) (c : ℂ)
    (hExp : (L).IsWeylAlternatingExpansion B S Θ ψ c) :
    (M).IsWeylAlternatingExpansion B₀ S₀ (Θ ∘ (e).symm)
      (ψ.comp (E).symm.toMulEquiv.toMonoidHom) c := by
  obtain ⟨ηW, ε, hWeyl, hsum⟩ := hExp
  refine ⟨fun w x => ηW ((W).symm w) ((E).symm x), ε ∘ (W).symm, ?_, ?_⟩
  · intro n₀ Q₀ hQ₀
    let n := (eN).symm n₀
    have hn : eN n = n₀ := (eN).apply_symm_apply n₀
    have hw : (W).symm (n₀ : (M).cartanWeylGroup B₀) = (n : (L).cartanWeylGroup B) := by
      apply (W).injective
      rw [MulEquiv.apply_symm_apply, leviCartanWeylGroupEquiv_mk, hn]
    let hS := P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ
    let hS₀ := P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
    have hQ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hL hB n S _).mpr rfl
    obtain ⟨hε, hη⟩ := hWeyl n _ hQ
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, hw, hε, P.leviImaginarySignature_eq h𝔥 hSplit hLie hL hM hI hΦ, hn,
        ← (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hM hB₀ n₀ S₀ Q₀).mp hQ₀]
    · funext x
      obtain ⟨y, rfl⟩ := (E).surjective x
      change ηW ((W).symm (n₀ : (M).cartanWeylGroup B₀)) ((E).symm (E y)) = _
      rw [hw, hη, ContinuousMulEquiv.symm_apply_apply,
        rhoCoverWeylTranslate_eq hL hB hS n hQ, rhoCoverWeylTranslate_eq hM hB₀ hS₀ n₀ hQ₀,
        ← hn, ← P.leviCartanCoverEquiv_rhoCoverWeylHom h𝔥 hSplit hLie hL hM hI hΦ]
      change (ψ _ : ℂ) = (ψ ((E).symm (E _)) : ℂ)
      rw [ContinuousMulEquiv.symm_apply_apply]
  · intro x hx
    obtain ⟨y, rfl⟩ := (E).surjective x
    have hs := hsum y ((P.leviCartanCoverEquiv_mem_regular_iff h𝔥 hSplit hLie Φ y).mp hx)
    rw [P.leviWeylNumerator_eq h𝔥 hSplit hLie Θ] at hs
    rw [← finsum_comp_equiv (W).symm.toEquiv] at hs
    simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
    exact hs

end Langlands.RealReductive.ParabolicPair
