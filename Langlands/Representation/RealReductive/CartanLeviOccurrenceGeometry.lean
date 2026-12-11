import Langlands.Representation.RealReductive.CartanEvenFourierCoefficient
import Langlands.Representation.RealReductive.CartanLeviCoverWeyl

/-! # Regularity and Weyl stabilizers on the compact Levi cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

open Classical Filter RealReductiveGroup
open scoped _root_.Topology

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hLie : ZeroLeviLieAlgebraStatement.{u, v})
  (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "h𝔟" => IsCompactCartan.isThetaStableCartan P.zeroLevi
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "B" => P.zeroLevi.cartanSubgroup 𝔟
local notation "T" => R.cartanCompactPart 𝔥
local notation "H" => R.cartanSubgroup 𝔥
local notation "L" => R.rhoCover 𝔥 ΦI

include hR in
/-- Regular points are dense on the compact Levi cover. A regular curve in
the attaching Cartan projects to a curve regular for the imaginary roots. -/
theorem dense_zeroLeviCoverRegularSet :
    Dense (P.zeroLevi.rhoCoverRegularSet 𝔟 Ψ) := by
  obtain ⟨i, hi⟩ := P.exists_zeroLeviCartanGroup_equiv hLie h𝔥 hSplit
  obtain ⟨p, hp⟩ := R.exists_cartanSubgroupPolar h𝔥
  let j : T →* H := Subgroup.inclusion inf_le_left
  have hp0 (t : T) : p (t, 0) = j t := by
    apply Subtype.ext
    apply Subtype.ext
    change (p (t, 0) : G) = (t : G)
    simp only [hp, ZeroMemClass.coe_zero, R.exp_zero, mul_one]
  have hp_mul (t : T) (X : R.cartanSplitSubspace 𝔥) : p (t, X) = j t * p (1, X) := by
    apply Subtype.ext
    apply Subtype.ext
    change (p (t, X) : G) = (t : G) * (p (1, X) : G)
    simp only [hp, Subgroup.coe_one, one_mul]
  have hp_split (X : R.cartanSplitSubspace 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsImaginaryCartanRoot 𝔥 α) :
      R.cartanRootCharacter 𝔥 α (p (1, X)) = 1 := by
    let Z : 𝔥 := ⟨X, X.2.1⟩
    have hZero : (X : R.lieAlgebra) ∈ R.lieZeroGroup := X.2.2.2
    rw [← R.range_zeroLieAlgebraInclusion] at hZero
    obtain ⟨W, hW⟩ := hZero
    have hW' : (W : 𝔸) = ((X : R.lieAlgebra) : 𝔸) := congrArg Subtype.val hW
    let Y : R.cartanZeroLieAlgebra 𝔥 := ⟨Z, ⟨⟨Z, rfl⟩, hW' ▸ W.2⟩⟩
    have hY : R.cartanZeroToCartan 𝔥 Y = Z :=
      R.cartanInclusion_injective 𝔥 (cartanInclusion_cartanZeroToCartan Y)
    have hRoots (β : 𝔥 →ₗ[ℝ] ℂ) (hβ : β ∈ ΦI) : R.IsCartanRoot 𝔥 β :=
      (Finset.mem_filter.mp hβ).2.1
    have hExp : p (1, X) = (rhoCoverExpOfRoots hR h𝔥 hRoots Y).val.1 := by
      apply Subtype.ext
      apply Subtype.ext
      simp only [hp, Subgroup.coe_one, one_mul, coe_rhoCoverExpOfRoots_base hR h𝔥 hRoots, hY]
      rfl
    rw [hExp]
    exact cartanRootCharacter_rhoCoverExp_base_eq_one_of_imaginary hR h𝔥 hRoots hα Y
      (hY.symm ▸ X.2.2.1)
  let k (h : H) : B := i.symm (p.symm h).1
  have hk : Continuous k := i.symm.continuous.comp p.symm.continuous.fst
  have hk0 (b : B) : k (j (i b)) = b := by
    change i.symm (p.symm (j (i b))).1 = b
    rw [← hp0, p.symm_apply_apply, i.symm_apply_apply]
  have hk_root (h : H) (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsImaginaryCartanRoot 𝔥 α) :
      P.zeroLevi.cartanRootCharacter 𝔟 (α.comp (P.zeroLeviCartanInclusion hLie h𝔥 hSplit)) (k h) =
        R.cartanRootCharacter 𝔥 α h := by
    obtain ⟨⟨t, X⟩, rfl⟩ := p.surjective h
    have hkt : k (p (t, X)) = i.symm t := by
      change i.symm (p.symm (p (t, X))).1 = _
      rw [p.symm_apply_apply]
    rw [hkt, P.zeroLeviCartanRootCharacter_eq hLie h𝔥 hSplit hα (i.symm t) (j t)
      ((hi (i.symm t)).trans (by rw [i.apply_symm_apply]; rfl)), hp_mul, map_mul, hp_split X α hα, mul_one]
  intro b
  obtain ⟨s, hs, hs0, hsc⟩ := exists_rhoCoverLift_continuousAt b
  obtain ⟨c, hc, hc0, hreg⟩ :=
    R.exists_eventually_isRegular_cartanSubgroup_curve hR h𝔥.1 (j (i b.val.1))
  have hc' : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 (j (i b.val.1))) :=
    (hc.tendsto' 0 _ hc0).mono_left nhdsWithin_le_nhds
  have hkc : Tendsto (k ∘ c) (𝓝[≠] (0 : ℝ)) (𝓝 b.val.1) :=
    hk0 b.val.1 ▸ hk.continuousAt.tendsto.comp hc'
  have ht : Tendsto (s ∘ k ∘ c) (𝓝[≠] (0 : ℝ)) (𝓝 b) := hs0 ▸ hsc.tendsto.comp hkc
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [hreg] with t ht β hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  have hImag := (Finset.mem_filter.mp hα).2
  rw [Function.comp_apply, Function.comp_apply, hs, hk_root _ α hImag]
  exact cartanRootCharacter_ne_one_of_regular hR h𝔥 hImag.1 (c t) ht

/-- Restriction to the compact factor and inversion preserve genuineness. -/
theorem isGenuineRhoCoverCharacter_zeroLevi
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ b : P.zeroLevi.rhoCover 𝔟 Ψ,
      (b.val.1 : G) = ((e b : L).val.1 : G) ∧ b.val.2 = (e b : L).val.2)
    {ηI : L →* ℂˣ} (hηI : R.IsGenuineRhoCoverCharacter 𝔥 ΦI ηI) :
    P.zeroLevi.IsGenuineRhoCoverCharacter 𝔟 Ψ
      ((ηI⁻¹).comp ((R.rhoCoverCompactPart 𝔥 ΦI).subtype.comp e.toMulEquiv.toMonoidHom)) := by
  refine ⟨hηI.1.inv.comp (continuous_subtype_val.comp e.continuous), ?_⟩
  intro x y h₁ h₂
  change (ηI (e y : L))⁻¹ = -(ηI (e x : L))⁻¹
  have hBase : (e y : L).val.1 = (e x : L).val.1 :=
    Subtype.ext (Subtype.ext ((he y).1.symm.trans
      ((congrArg (fun b : B => (b : G)) h₁).trans (he x).1)))
  rw [hηI.2 (e x : L) (e y : L) hBase ((he y).2.symm.trans (h₂.trans (congrArg Neg.neg (he x).2))),
    neg_inv]

include hR in
/-- A negative stabilizer of the compact Levi character lifts to a negative
stabilizer of the imaginary Cartan character. -/
theorem hasNegativeImaginaryStabilizer_of_zeroLevi (hM : P.zeroLevi.IsInnerType)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ b : P.zeroLevi.rhoCover 𝔟 Ψ,
      (b.val.1 : G) = ((e b : L).val.1 : G) ∧ b.val.2 = (e b : L).val.2)
    {ηI : L →* ℂˣ}
    (hNeg : P.zeroLevi.HasNegativeImaginaryStabilizer 𝔟 Ψ
      ((ηI⁻¹).comp ((R.rhoCoverCompactPart 𝔥 ΦI).subtype.comp e.toMulEquiv.toMonoidHom))) :
    R.HasNegativeImaginaryStabilizer 𝔥 ΦI ηI := by
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  obtain ⟨n, Q, hQ, hSign, hψ⟩ := hNeg
  let N := P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI n
  let hΨ := P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
  have hQ' := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hM h𝔟 n Ψ Q).mp hQ
  have hImg := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI h𝔥 N ΦI _).mpr rfl
  refine ⟨N, _, hImg, ?_, ?_⟩
  · rw [← P.zeroLeviImaginarySignature_eq hLie h𝔥 hSplit hM hI hΦ n, ← hQ']
    exact hSign
  intro x
  rw [rhoCoverWeylTranslate_imaginary_eq hI h𝔥 N hΦ hImg]
  have hRoots (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ ΦI) : R.IsCartanRoot 𝔥 α :=
    (Finset.mem_filter.mp hα).2.1
  obtain ⟨y, Y, hY, rfl⟩ := exists_mul_rhoCoverExp_cartanCompactPart hR h𝔥 hRoots x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [(imaginaryRhoCoverWeylHom hI h𝔥 N hΦ).map_mul,
    P.imaginaryRhoCoverWeylHom_rhoCoverExp_split hLie h𝔥 hSplit hM hI hR hΦ n Y hY,
    P.imaginaryRhoCoverWeylHom_zeroLeviCartanRhoCover hLie h𝔥 hSplit hM hI hΦ e he n b]
  have hψb := hψ b
  rw [rhoCoverWeylTranslate_eq hM h𝔟 hΨ n hQ] at hψb
  have hb : ηI (e b : L) = ηI (e (rhoCoverWeylHom hM h𝔟 hΨ n b) : L) :=
    inv_injective (Units.ext hψb)
  simp only [map_mul, hb]

end Langlands.RealReductive.ParabolicPair
