import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Langlands.Representation.RealReductive.FullSliceZeroCartanParameters
import Langlands.Representation.RealReductive.ZeroReductiveCompactCartan
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # Discrete-series character formulas on a full norm-one slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) (hI : R.IsInnerType)
  (h₀ : R.zeroGroup = ⊤) (t : LieSubalgebra ℝ R.lieAlgebra)
  [ConnectedSpace G] (ht : R.IsCartanSubalgebra t)

local notation "S" => R.zeroReductive hI
local notation "t₀" => R.zeroCartanSubalgebra hI t
local notation "res" => R.zeroCartanRootRestriction hI t
local notation "B" => R.compactCartanSubgroup t
local notation "B₀" => compactCartanSubgroup (R.zeroReductive hI) (R.zeroCartanSubalgebra hI t)
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) B
local notation "N₀" => weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup) B₀

include h₀ ht in
private def zeroCartanFullSliceNormalizerEquiv : N₀ ≃* N := by
  let e := (R.fullSliceEquiv h₀).toMulEquiv
  let : ConnectedSpace R.zeroGroup :=
    (R.fullSliceEquiv h₀).toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hB : (B₀).map e.toMonoidHom = B := by
    ext g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
    exact R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t ht x
  have hN : (N₀).map e.toMonoidHom = N := by
    simp only [weylNormalizer, connectedComponentOfOne_eq_top, top_inf_eq]
    rw [Subgroup.map_equiv_normalizer_eq B₀ e, hB]
  exact (e.subgroupMap N₀).trans (MulEquiv.subgroupCongr hN)

include h₀ ht in
private theorem mem_zeroCartanFullSliceCentralizer_iff (g : R.zeroGroup) :
    g ∈ Subgroup.centralizer (B₀ : Set R.zeroGroup) ↔
      (g : G) ∈ Subgroup.centralizer (B : Set G) := by
  let e := R.fullSliceEquiv h₀
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg b hb
    obtain ⟨x, rfl⟩ := e.surjective b
    exact congrArg e (hg x ((R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t ht x).mpr hb))
  · intro hg b hb
    exact e.injective (hg (b : G)
      ((R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t ht b).mp hb))

include h₀ ht in
/-- The compact Weyl quotient is unchanged on passing to the full norm-one slice. -/
def zeroCartanFullSliceWeylEquiv : (S).compactWeylGroup t₀ ≃ R.compactWeylGroup t := by
  let e := R.zeroCartanFullSliceNormalizerEquiv hI h₀ t ht
  let : ConnectedSpace R.zeroGroup :=
    (R.fullSliceEquiv h₀).toHomeomorph.connectedSpace_iff.mpr inferInstance
  refine Quotient.congr e.toEquiv ?_
  intro n m
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change n⁻¹ * m ∈ _ ↔ (e n)⁻¹ * e m ∈ _
  rw [← map_inv e, ← map_mul e, weylConjugation_ker, weylConjugation_ker]
  change ((n⁻¹ * m : N₀) : R.zeroGroup) ∈
      Subgroup.connectedComponentOfOne R.zeroGroup ⊓ Subgroup.centralizer (B₀ : Set R.zeroGroup) ↔
    (((n⁻¹ * m : N₀) : R.zeroGroup) : G) ∈
      Subgroup.connectedComponentOfOne G ⊓ Subgroup.centralizer (B : Set G)
  simpa only [connectedComponentOfOne_eq_top, top_inf_eq] using
    R.mem_zeroCartanFullSliceCentralizer_iff hI h₀ t ht (n⁻¹ * m : N₀)

private theorem zeroCartanFullSliceWeylEquiv_mk (n : N₀) :
    R.zeroCartanFullSliceWeylEquiv hI h₀ t ht (QuotientGroup.mk n) =
      QuotientGroup.mk (R.zeroCartanFullSliceNormalizerEquiv hI h₀ t ht n) :=
  rfl

private theorem isCharacterDifferential_of_zeroCartanFullSlice {lam : t →ₗ[ℝ] ℂ}
    {ξ : B₀ →* ℂˣ} (hξ : (S).IsCharacterDifferential t₀ ξ (res lam)) :
    R.IsCharacterDifferential t (ξ.comp (R.zeroCartanFullSliceGroupEquiv hI h₀ t ht).symm.toMonoidHom)
      lam := by
  intro X b hb
  obtain ⟨Y, rfl⟩ := (R.zeroCartanFullSliceEquiv hI h₀ t).surjective X
  apply hξ Y
  apply Subtype.ext
  rw [R.coe_exp_zeroReductive]
  exact hb

include h₀ in
/-- The discrete-series formula for the restricted parameter gives the ambient formula. -/
theorem isDiscreteSeriesCharacterFormula_of_zeroCartanFullSlice
    (hCartan : R.IsCompactCartan t) (lam : t →ₗ[ℝ] ℂ) {Θ : (S).zeroGroup → ℂ}
    (hΘ : (S).IsDiscreteSeriesCharacterFormula t₀ (res lam) Θ) :
    R.IsDiscreteSeriesCharacterFormula t lam
      (Θ ∘ ((S).fullSliceEquiv (R.zeroGroup_zeroReductive hI)).symm) := by
  let eB := R.zeroCartanFullSliceGroupEquiv hI h₀ t hCartan.1
  let eN := R.zeroCartanFullSliceNormalizerEquiv hI h₀ t hCartan.1
  let eW := R.zeroCartanFullSliceWeylEquiv hI h₀ t hCartan.1
  let eZ := (S).fullSliceEquiv (R.zeroGroup_zeroReductive hI)
  have hpos := R.positiveRootsOfForm_zeroCartanFullSlice hI h₀ t hCartan.1 lam
  have hCartan₀ := R.isCompactCartan_zeroCartanSubalgebra hI hCartan.isEllipticCartan
  have hadj (m : R.zeroGroup) (hm : ∀ X ∈ t, R.adjoint (m : G) X ∈ t) :
      ∀ X ∈ t₀, (S).adjoint m X ∈ t₀ := by
    intro X hX
    exact hm (R.zeroLieInclusion hI X) hX
  obtain ⟨ξ, d, ζ, hcont, hweyl, hroot, hformula⟩ := hΘ
  refine ⟨fun w => (ξ (eW.symm w)).comp eB.symm.toMonoidHom, d ∘ eW.symm,
    fun α => (ζ (res α)).comp eB.symm.toMonoidHom,
    fun w => (hcont _).comp eB.symm.continuous, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨m, rfl⟩ := eN.surjective n
    have hm := hadj (m : R.zeroGroup) hn
    have hm' := hadj (m : R.zeroGroup)⁻¹ hn'
    obtain ⟨hξ, hd⟩ := hweyl m hm hm'
    have hw : eW (QuotientGroup.mk m) = QuotientGroup.mk (eN m) :=
      R.zeroCartanFullSliceWeylEquiv_mk hI h₀ t hCartan.1 m
    change R.IsCharacterDifferential t ((ξ (eW.symm (QuotientGroup.mk (eN m)))).comp
        eB.symm.toMonoidHom) _ ∧ d (eW.symm (QuotientGroup.mk (eN m))) = _
    rw [← hw, eW.symm_apply_apply]
    have hincl (X : t₀) : ∃ Y : t, ((X : (S).lieAlgebra) : A) = ((Y : R.lieAlgebra) : A) :=
      ⟨R.zeroCartanInclusion hI t X, rfl⟩
    have hdet := det_adjoint_restrict_eq_zeroReductive hI hincl hCartan₀.1 hCartan.1
      (m : R.zeroGroup) hn hm
    refine ⟨?_, hd.trans (congrArg (fun x : ℝ => (x : ℂ)) hdet.symm)⟩
    have hact : res (R.weylAct t (eN m : G) hn' lam) =
        (S).weylAct t₀ (m : R.zeroGroup) hm' (res lam) := by
      ext X
      rfl
    rw [hpos, R.rho_image_zeroCartanFullSlice hI h₀ t, ← hact, ← map_sub] at hξ
    exact R.isCharacterDifferential_of_zeroCartanFullSlice hI h₀ t hCartan.1 hξ
  · intro α hα b Y hY
    have hsurj : Function.Surjective (R.complexZeroLieInclusion hI) :=
      LinearMap.baseChange_surjective ℂ (R.zeroLieFullSliceEquiv hI h₀).surjective
    obtain ⟨Z, rfl⟩ := hsurj Y
    have hproj : (res (-α)).comp (R.zeroCartanProjection hI hCartan.1) = -α := by
      rw [map_neg, LinearMap.neg_comp, ← R.cartanRoot_eq_comp_zeroCartanProjection hI hCartan.1 hα.1]
    have hZ := R.complexZeroLieInclusion_mem_cartanRootSpace_iff hI hCartan.1 (res (-α)) Z
    rw [hproj] at hZ
    have hα₀ : res α ∈ (S).positiveRootsOfForm t₀ (res lam) := by
      rw [hpos]
      exact ⟨α, hα, rfl⟩
    let b₀ := eB.symm b
    have hz := hroot _ hα₀ b₀ Z (by
      simpa only [mem_rootSpace, mem_cartanRootSpace, map_neg] using hZ.mp hY)
    change R.complexAdjoint ((b₀ : R.zeroGroup) : G) (R.complexZeroLieInclusion hI Z) =
      ((ζ (res α) b₀ : ℂˣ) : ℂ) • R.complexZeroLieInclusion hI Z
    rw [R.complexAdjoint_complexZeroLieInclusion, hz, map_smul]
  · intro g hg hreg
    have hg₀ := (R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t hCartan.1 g).mpr hg
    have hreg₀ := (R.isRegular_zeroReductive_iff hI g).mpr hreg
    have hf := hformula (eZ.symm g) hg₀ hreg₀
    have hres : Function.Injective res := by
      intro α β he
      ext X
      obtain ⟨Y, rfl⟩ := (R.zeroCartanFullSliceEquiv hI h₀ t).surjective X
      exact congrArg (fun γ : t₀ →ₗ[ℝ] ℂ => γ Y) he
    have hb : eB.symm.toMonoidHom ⟨(g : G), hg⟩ = ⟨(eZ.symm g : R.zeroGroup), hg₀⟩ := rfl
    have hdim :
        Module.finrank ℝ (S).pSpace - Module.finrank ℝ (S).lieSplitComponent =
          Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent := by
      rw [(S).lieSplitComponent_eq_bot_of_isCompactCartan hCartan₀, finrank_bot, Nat.sub_zero,
        ← R.finrank_pSpace_zeroReductive_add hI, Nat.add_sub_cancel]
    rw [hpos, finprod_mem_image hres.injOn, ← finsum_comp_equiv eW.symm, hdim] at hf
    simpa only [Function.comp_apply, MonoidHom.comp_apply, hb] using hf

end Langlands.RealReductive.RealReductiveGroup
