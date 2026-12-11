import Langlands.Representation.RealReductive.CartanCentralLeviCover

/-! # Character numerators on the elliptic ambient and compact zero-Levi covers -/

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
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) (hI : R.IsInnerType) (hEll : R.IsEllipticCartan 𝔥)
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)

local notation "M" => P.zeroLevi
local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "E" => P.centralLeviCartanCoverEquiv h𝔥 hSplit hLie hI hEll hΦ
local notation "CG" => R.rhoCover 𝔥 Φ
local notation "CM" => RealReductiveGroup.rhoCover M 𝔟 Ψ

private theorem centralLeviCartanCoverEquiv_symm_coe (x : CG) :
    (((E).symm x).val.1 : G) = (x.val.1 : G) ∧ ((E).symm x).val.2 = x.val.2 := by
  have h := P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ ((E).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Pullback of a genuine compact-cover character to the ambient elliptic cover. -/
theorem isGenuineRhoCoverCharacter_comp_centralLeviCartanCoverEquiv_symm
    (ψ : CM →* ℂˣ) (hψ : (M).IsGenuineRhoCoverCharacter 𝔟 Ψ ψ) :
    R.IsGenuineRhoCoverCharacter 𝔥 Φ (ψ.comp (E).symm.toMulEquiv.toMonoidHom) := by
  refine ⟨hψ.1.comp (E).symm.continuous, fun x y hxy hflip => hψ.2 ((E).symm x) ((E).symm y) ?_ ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rw [(P.centralLeviCartanCoverEquiv_symm_coe h𝔥 hSplit hLie hI hEll hΦ y).1,
      (P.centralLeviCartanCoverEquiv_symm_coe h𝔥 hSplit hLie hI hEll hΦ x).1, hxy]
  · rw [(P.centralLeviCartanCoverEquiv_symm_coe h𝔥 hSplit hLie hI hEll hΦ y).2,
      (P.centralLeviCartanCoverEquiv_symm_coe h𝔥 hSplit hLie hI hEll hΦ x).2, hflip]

/-- Pullback of a genuine ambient character to the compact zero-Levi cover. -/
theorem isGenuineRhoCoverCharacter_comp_centralLeviCartanCoverEquiv
    (η : CG →* ℂˣ) (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) :
    (M).IsGenuineRhoCoverCharacter 𝔟 Ψ (η.comp (E).toMulEquiv.toMonoidHom) := by
  refine ⟨hη.1.comp (E).continuous, fun x y hxy hflip => hη.2 (E x) (E y) ?_ ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    rw [(P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ y).1,
      (P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ x).1, hxy]
  · rw [(P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ y).2,
      (P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ x).2, hflip]

private theorem mem_rhoCoverRegularSet_iff_denominator_ne_zero
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (T : RealReductiveGroup 𝔸 H) {𝔞 : LieSubalgebra ℝ T.lieAlgebra}
    {Q : Finset (𝔞 →ₗ[ℝ] ℂ)} (x : T.rhoCover 𝔞 Q) :
    x ∈ T.rhoCoverRegularSet 𝔞 Q ↔ T.weylDenominator 𝔞 Q x ≠ 0 := by
  have hunit : (x.val.2 : ℂ) ≠ 0 := x.val.2.ne_zero
  simp only [rhoCoverRegularSet, Set.mem_ofPred, weylDenominator, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, sub_ne_zero]
  rw [and_iff_right hunit]
  apply forall_congr' fun α => imp_congr_right fun _ => ?_
  rw [ne_comm, ← Units.val_one]
  simp only [ne_eq, Units.val_inj, eq_comm (a := (1 : ℂˣ)), inv_eq_one]

private theorem centralLeviCartanCoverEquiv_mem_regular_iff (x : CM) :
    E x ∈ R.rhoCoverRegularSet 𝔥 Φ ↔ x ∈ (M).rhoCoverRegularSet 𝔟 Ψ := by
  rw [mem_rhoCoverRegularSet_iff_denominator_ne_zero, mem_rhoCoverRegularSet_iff_denominator_ne_zero,
    P.centralLeviWeylDenominator_eq h𝔥 hSplit hLie hI hEll hΦ x]

variable (hP : P.leviSubgroup = ⊤)

local notation "e" => P.fullLeviSliceEquiv hP

private theorem centralLeviWeylNumerator_eq (Θ : R.zeroGroup → ℂ) (x : CM) :
    (M).weylDenominator 𝔟 Ψ x * (Θ ∘ (e).symm) x.val.1 =
      R.weylDenominator 𝔥 Φ (E x) * Θ (E x).val.1 := by
  have he : e ((E x).val.1 : R.zeroGroup) = (x.val.1 : (M).zeroGroup) :=
    Subtype.ext (Subtype.ext (P.centralLeviCartanCoverEquiv_coe h𝔥 hSplit hLie hI hEll hΦ x).1)
  rw [P.centralLeviWeylDenominator_eq h𝔥 hSplit hLie hI hEll hΦ, Function.comp_apply,
    ← he, ContinuousMulEquiv.symm_apply_apply]

/-- The nonzero coefficient at the pulled-back character is preserved on the compact cover. -/
theorem isRhoCoverCoefficient_zeroLevi_of_centralLevi (Θ : R.zeroGroup → ℂ)
    (ψ : CM →* ℂˣ) (b : ℂ)
    (hb : R.IsRhoCoverCoefficient 𝔥 Φ Θ (ψ.comp (E).symm.toMulEquiv.toMonoidHom) b) :
    (M).IsRhoCoverCoefficient 𝔟 Ψ (Θ ∘ (e).symm) ψ b := by
  obtain ⟨s, a, hn, hcont, hsum⟩ := hb
  let F : (CG →* ℂˣ) ≃ (CM →* ℂˣ) := (E).symm.toMulEquiv.monoidHomCongrLeftEquiv
  have hF : F.symm ψ = ψ.comp (E).symm.toMulEquiv.toMonoidHom := rfl
  refine ⟨s.image F, a ∘ F.symm, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp hm
    apply hn
    rwa [← hF, ← he, F.symm_apply_apply]
  · intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
    exact (hcont γ' hγ').comp (E).continuous
  · intro x hx
    have hs := hsum (E x) ((P.centralLeviCartanCoverEquiv_mem_regular_iff h𝔥 hSplit hLie hI hEll hΦ x).mpr hx)
    rw [P.centralLeviWeylNumerator_eq h𝔥 hSplit hLie hI hEll hΦ hP Θ, Finset.sum_image F.injective.injOn]
    change _ = _ + ∑ γ ∈ s, a (F.symm (F γ)) * (γ (E x) : ℂ)
    simp only [Equiv.symm_apply_apply]
    change _ = b * (ψ x : ℂ) + _
    change _ = b * (ψ ((E).symm (E x)) : ℂ) + _ at hs
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hs

variable (hM : P.zeroLevi.IsInnerType)

local notation "h𝔟" => IsCompactCartan.isThetaStableCartan M
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "hΨ" => P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
local notation "N" => P.centralLeviCartanNormalizerEquiv h𝔥 hSplit hLie hI hEll hP
local notation "W" => P.centralLeviCartanWeylGroupEquiv h𝔥 hSplit hLie hI hEll hP

include hP hM in
/-- A negative stabilizer of the ambient pullback gives a negative compact-cover stabilizer. -/
theorem hasNegativeImaginaryStabilizer_zeroLevi_of_centralLevi (ψ : CM →* ℂˣ)
    (hNeg : R.HasNegativeImaginaryStabilizer 𝔥 Φ (ψ.comp (E).symm.toMulEquiv.toMonoidHom)) :
    (M).HasNegativeImaginaryStabilizer 𝔟 Ψ ψ := by
  obtain ⟨n, Q, hQ, hSign, hψ⟩ := hNeg
  let m := N n
  have hm : (N).symm m = n := (N).symm_apply_apply n
  have hQ₀ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hM h𝔟 m Ψ _).mpr rfl
  refine ⟨m, _, hQ₀, ?_, ?_⟩
  · rw [P.centralLeviImaginarySignature_eq h𝔥 hSplit hLie hI hEll hΦ hP hM, hm,
      ← (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI h𝔥 n Φ Q).mp hQ]
    exact hSign
  · intro x
    have hx := hψ (E x)
    rw [rhoCoverWeylTranslate_eq hI h𝔥 hΦ n hQ, ← hm,
      ← P.centralLeviCartanCoverEquiv_rhoCoverWeylHom h𝔥 hSplit hLie hI hEll hΦ hP hM m x] at hx
    rw [rhoCoverWeylTranslate_eq hM h𝔟 hΨ m hQ₀]
    change (ψ ((E).symm (E x)) : ℂ) = (ψ ((E).symm (E _)) : ℂ) at hx
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hx

include hM in
/-- Reindexing by the Weyl group equivalence transports the signed expansion of the numerator. -/
theorem isWeylAlternatingExpansion_zeroLevi_of_centralLevi (Θ : R.zeroGroup → ℂ)
    (η : CG →* ℂˣ) (c : ℂ) (hExp : R.IsWeylAlternatingExpansion 𝔥 Φ Θ η c) :
    (M).IsWeylAlternatingExpansion 𝔟 Ψ (Θ ∘ (e).symm)
      (η.comp (E).toMulEquiv.toMonoidHom) c := by
  obtain ⟨ηW, ε, hWeyl, hsum⟩ := hExp
  refine ⟨fun w x => ηW ((W).symm w) (E x), ε ∘ (W).symm, ?_, ?_⟩
  · intro m Q₀ hQ₀
    let n := (N).symm m
    have hw : (W).symm (m : (M).cartanWeylGroup 𝔟) = (n : R.cartanWeylGroup 𝔥) := by
      apply (W).injective
      rw [MulEquiv.apply_symm_apply, centralLeviCartanWeylGroupEquiv_mk,
        show N n = m from (N).apply_symm_apply m]
    have hQ := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI h𝔥 n Φ _).mpr rfl
    obtain ⟨hε, hη⟩ := hWeyl n _ hQ
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, hw, hε,
        (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hM h𝔟 m Ψ Q₀).mp hQ₀,
        P.centralLeviImaginarySignature_eq h𝔥 hSplit hLie hI hEll hΦ hP hM m]
    · funext x
      change ηW ((W).symm (m : (M).cartanWeylGroup 𝔟)) (E x) = _
      rw [hw, hη, rhoCoverWeylTranslate_eq hI h𝔥 hΦ n hQ,
        rhoCoverWeylTranslate_eq hM h𝔟 hΨ m hQ₀]
      change (η (rhoCoverWeylHom hI h𝔥 hΦ n (E x)) : ℂ) = (η (E (rhoCoverWeylHom hM h𝔟 hΨ m x)) : ℂ)
      rw [P.centralLeviCartanCoverEquiv_rhoCoverWeylHom h𝔥 hSplit hLie hI hEll hΦ hP hM m x]
  · intro x hx
    rw [P.centralLeviWeylNumerator_eq h𝔥 hSplit hLie hI hEll hΦ hP Θ]
    have hs := hsum (E x) ((P.centralLeviCartanCoverEquiv_mem_regular_iff h𝔥 hSplit hLie hI hEll hΦ x).mpr hx)
    rw [← finsum_comp_equiv (W).symm.toEquiv] at hs
    exact hs

end Langlands.RealReductive.ParabolicPair
