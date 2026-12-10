import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanZeroReductive
import Langlands.Representation.RealReductive.ZeroReductiveInnerType

/-! # Restriction of Cartan roots to the zero Lie algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra} (hI : R.IsInnerType)

local notation "S" => R.zeroReductive hI
local notation "h₀" => R.zeroCartanSubalgebra hI h
local notation "ι" => R.zeroCartanInclusion hI h
local notation "ιC" => R.complexZeroLieInclusion hI

private def cartanSplitPart (hh : R.IsCartanSubalgebra h) (Y : h) : h :=
  ⟨R.lieSplitProjection Y, by
    apply le_of_eq hh.self_normalizing
    apply (h.mem_normalizer_iff _).mpr
    intro Z _
    have hc : ⁅(R.lieSplitProjection Y : R.lieAlgebra), Z⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr
        (R.commute_of_mem_lieSplitComponent (R.lieSplitProjection Y).property Z).eq)
    rw [hc]
    exact h.zero_mem⟩

/-- The Cartan projection onto its intersection with `⁰𝔤`, along the central split Lie algebra. -/
def zeroCartanProjection (hh : R.IsCartanSubalgebra h) : h →ₗ[ℝ] h₀ :=
  ((R.lieZeroProjection hI).comp h.incl.toLinearMap).codRestrict (h₀).toSubmodule fun Y => by
    change R.zeroLieInclusion hI (R.lieZeroProjection hI (Y : R.lieAlgebra)) ∈ h
    rw [eq_sub_of_add_eq (R.zeroLieInclusion_lieZeroProjection_add hI Y)]
    exact h.sub_mem Y.property (R.cartanSplitPart hh Y).property

local notation "π₀" => R.zeroCartanProjection hI

private theorem zeroCartanInclusion_projection_add (hh : R.IsCartanSubalgebra h) (Y : h) :
    ι (π₀ hh Y) + R.cartanSplitPart hh Y = Y :=
  Subtype.ext (R.zeroLieInclusion_lieZeroProjection_add hI Y)

@[simp]
theorem zeroCartanProjection_inclusion (hh : R.IsCartanSubalgebra h) (Y : h₀) :
    π₀ hh (ι Y) = Y := by
  let Z := R.zeroLieInclusion hI Y.val
  have hsum := R.zeroLieInclusion_lieZeroProjection_add hI Z
  have hs : (R.lieSplitProjection Z : R.lieAlgebra) = 0 := by
    apply R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hI
      (R.lieSplitProjection Z).property
    rw [eq_sub_of_add_eq' hsum]
    exact R.lieZeroGroup.sub_mem (R.zeroLieInclusion_mem_lieZeroGroup hI Y.val)
      (R.zeroLieInclusion_mem_lieZeroGroup hI _)
  rw [hs, add_zero] at hsum
  exact Subtype.ext (R.zeroLieInclusion_injective hI hsum)

/-- Restriction of linear forms on the Cartan to the Cartan in `⁰𝔤`. -/
def zeroCartanRootRestriction (h : LieSubalgebra ℝ R.lieAlgebra) :
    (h →ₗ[ℝ] ℂ) →ₗ[ℝ] (R.zeroCartanSubalgebra hI h →ₗ[ℝ] ℂ) :=
  LinearMap.lcomp ℝ ℂ (R.zeroCartanInclusion hI h).toLinearMap

local notation "res" => R.zeroCartanRootRestriction hI h

@[simp]
theorem zeroCartanRootRestriction_comp_projection (hh : R.IsCartanSubalgebra h)
    (β : h₀ →ₗ[ℝ] ℂ) : res (β.comp (π₀ hh)) = β := by
  ext Y
  exact congrArg β (R.zeroCartanProjection_inclusion hI hh Y)

/-- Each original Cartan root is recovered from its restriction by the Cartan projection. -/
theorem cartanRoot_eq_comp_zeroCartanProjection (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    α = (res α).comp (π₀ hh) := by
  ext Y
  conv_lhs => rw [← R.zeroCartanInclusion_projection_add hI hh Y]
  rw [map_add, R.root_apply_eq_zero_of_mem_center hα (R.cartanSplitPart hh Y)
    (R.lieSplitProjection Y).property.2, add_zero]
  rfl

private theorem tmul_cartan_lie_eq_projection (hh : R.IsCartanSubalgebra h)
    (Y : h) (X : R.complexLieAlgebra) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ =
      ⁅ιC ((1 : ℂ) ⊗ₜ[ℝ] (π₀ hh Y).val), X⁆ := by
  have hcentral :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ((R.cartanSplitPart hh Y : h) : R.lieAlgebra), X⁆ = 0 := by
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (R.lieSplitProjection Y : R.lieAlgebra), X⁆ = 0
    induction X using TensorProduct.inductionOn with
    | tmul z W =>
      have hW := (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp
        (R.lieSplitProjection Y).property.2 W
      rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew, hW, neg_zero,
        TensorProduct.tmul_zero]
    | add U V hU hV => rw [LieRing.lie_add, hU, hV, add_zero]
  rw [R.complexZeroLieInclusion_tmul]
  conv_lhs => rw [← R.zeroCartanInclusion_projection_add hI hh Y]
  rw [AddMemClass.coe_add, TensorProduct.tmul_add, LieRing.add_lie, hcentral, add_zero]
  rfl

/-- The complexified inclusion intertwines root-space membership for forms extended by projection. -/
theorem complexZeroLieInclusion_mem_cartanRootSpace_iff (hh : R.IsCartanSubalgebra h)
    (β : h₀ →ₗ[ℝ] ℂ) (X : (S).complexLieAlgebra) :
    ιC X ∈ R.cartanRootSpace h (β.comp (π₀ hh)) ↔ X ∈ (S).cartanRootSpace h₀ β := by
  rw [mem_cartanRootSpace, mem_cartanRootSpace]
  constructor
  · intro hX Y
    apply R.complexZeroLieInclusion_injective hI
    rw [R.complexZeroLieInclusion_lie, R.complexZeroLieInclusion_tmul, map_smul]
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (ι Y : R.lieAlgebra), ιC X⁆ = β Y • ιC X
    simpa only [LinearMap.comp_apply, R.zeroCartanProjection_inclusion hI hh] using hX (ι Y)
  · intro hX Y
    rw [R.tmul_cartan_lie_eq_projection hI hh, ← R.complexZeroLieInclusion_lie,
      hX (π₀ hh Y), map_smul]
    rfl

private theorem exists_complexZeroLieInclusion_eq_of_mem_cartanRootSpace
    (hh : R.IsCartanSubalgebra h) {α : h →ₗ[ℝ] ℂ} (hα : α ≠ 0)
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace h α) :
    ∃ X₀ : (S).complexLieAlgebra, ιC X₀ = X := by
  obtain ⟨Y, hY⟩ : ∃ Y, α Y ≠ 0 := by
    by_contra! hzero
    exact hα (LinearMap.ext hzero)
  obtain ⟨X₀, hX₀⟩ := R.exists_sub_complexZeroLieInclusion_mem_center hI X
  let Z := (1 : ℂ) ⊗ₜ[ℝ] (π₀ hh Y).val
  have hbracket : ⁅ιC Z, X⁆ = ⁅ιC Z, ιC X₀⁆ :=
    sub_eq_zero.mp (by simpa only [lie_sub] using
      (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hX₀ (ιC Z))
  refine ⟨(α Y)⁻¹ • ⁅Z, X₀⁆, ?_⟩
  rw [map_smul, R.complexZeroLieInclusion_lie, ← hbracket,
    ← R.tmul_cartan_lie_eq_projection hI hh Y, (mem_cartanRootSpace R h).mp hX Y,
    inv_smul_smul₀ hY]

/-- Extending by projection is an inverse to restriction on roots. -/
theorem isCartanRoot_comp_zeroCartanProjection_iff (hh : R.IsCartanSubalgebra h)
    (β : h₀ →ₗ[ℝ] ℂ) : R.IsCartanRoot h (β.comp (π₀ hh)) ↔ (S).IsCartanRoot h₀ β := by
  have hne : β.comp (π₀ hh) ≠ 0 ↔ β ≠ 0 := by
    constructor
    · rintro hn rfl
      exact hn (LinearMap.zero_comp _)
    · intro hn he
      apply hn
      rw [← R.zeroCartanRootRestriction_comp_projection hI hh β, he, map_zero]
  constructor
  · rintro ⟨hβ, hspace⟩
    obtain ⟨X, hX, hXne⟩ := (R.cartanRootSpace h _).ne_bot_iff.mp hspace
    obtain ⟨X₀, rfl⟩ := R.exists_complexZeroLieInclusion_eq_of_mem_cartanRootSpace hI hh hβ hX
    exact ⟨hne.mp hβ, ((S).cartanRootSpace h₀ _).ne_bot_iff.mpr ⟨X₀,
      (R.complexZeroLieInclusion_mem_cartanRootSpace_iff hI hh β X₀).mp hX,
      fun he => hXne (by rw [he, map_zero])⟩⟩
  · rintro ⟨hβ, hspace⟩
    obtain ⟨X₀, hX₀, hX₀ne⟩ := ((S).cartanRootSpace h₀ _).ne_bot_iff.mp hspace
    exact ⟨hne.mpr hβ, (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨ιC X₀,
      (R.complexZeroLieInclusion_mem_cartanRootSpace_iff hI hh β X₀).mpr hX₀,
      fun he => hX₀ne (R.complexZeroLieInclusion_injective hI (he.trans (map_zero ιC).symm))⟩⟩

theorem isCartanRoot_zeroCartanRootRestriction (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : (S).IsCartanRoot h₀ (res α) :=
  (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh (res α)).mp
    (R.cartanRoot_eq_comp_zeroCartanProjection hI hh hα ▸ hα)

open Classical in
/-- The image of a finite set of roots under restriction to the zero Cartan. -/
def zeroCartanPositiveSystem (h : LieSubalgebra ℝ R.lieAlgebra) (P : Finset (h →ₗ[ℝ] ℂ)) :
    Finset (R.zeroCartanSubalgebra hI h →ₗ[ℝ] ℂ) :=
  P.image (R.zeroCartanRootRestriction hI h)

private theorem mem_zeroCartanPositiveSystem_iff (hh : R.IsCartanSubalgebra h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) (β : h₀ →ₗ[ℝ] ℂ) :
    β ∈ R.zeroCartanPositiveSystem hI h P ↔ β.comp (π₀ hh) ∈ P := by
  classical
  unfold zeroCartanPositiveSystem
  rw [Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rwa [← R.cartanRoot_eq_comp_zeroCartanProjection hI hh ((hP.1 α).mpr (Or.inl hα))]
  · intro hβ
    exact ⟨_, hβ, R.zeroCartanRootRestriction_comp_projection hI hh β⟩

/-- Restriction to the zero Cartan preserves the finite positive system axioms. -/
theorem isCartanPositiveSystem_zeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) :
    (S).IsCartanPositiveSystem h₀ (R.zeroCartanPositiveSystem hI h P) := by
  have hm := R.mem_zeroCartanPositiveSystem_iff hI hh hP
  refine ⟨fun β => ?_, fun β hβ => ?_, fun β hβ γ hγ hroot => ?_⟩
  · rw [hm, hm, LinearMap.neg_comp, ← R.isCartanRoot_comp_zeroCartanProjection_iff hI hh]
    exact hP.1 _
  · rw [hm, LinearMap.neg_comp]
    exact hP.2.1 _ ((hm _).mp hβ)
  · rw [hm, LinearMap.add_comp]
    apply hP.2.2 _ ((hm _).mp hβ) _ ((hm _).mp hγ)
    rw [← LinearMap.add_comp]
    exact (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh _).mpr hroot

/-- The half sum of the restricted positive roots is the restriction of the original half sum. -/
theorem rhoFunctional_zeroCartanPositiveSystem (hh : R.IsCartanSubalgebra h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) :
    (S).rhoFunctional h₀ (R.zeroCartanPositiveSystem hI h P) = res (R.rhoFunctional h P) := by
  classical
  unfold rhoFunctional zeroCartanPositiveSystem
  rw [map_smul, map_sum, Finset.sum_image]
  intro α hα β hβ he
  calc
    α = (res α).comp (π₀ hh) :=
      R.cartanRoot_eq_comp_zeroCartanProjection hI hh ((hP.1 α).mpr (Or.inl hα))
    _ = (res β).comp (π₀ hh) := congrArg (fun f : h₀ →ₗ[ℝ] ℂ => f.comp (π₀ hh)) he
    _ = β := (R.cartanRoot_eq_comp_zeroCartanProjection hI hh ((hP.1 β).mpr (Or.inl hβ))).symm

/-- The two trace-dual coroot vectors agree under the inclusion of Lie algebras. -/
theorem zeroCartanInclusion_corootVector (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    ι ((S).corootVector h₀ (res α)) = R.corootVector h α := by
  obtain ⟨H₀, hH₀⟩ := R.exists_zeroLieInclusion_eq hI (R.corootVector_mem_lieZeroGroup hh hα)
  let H : h₀ := ⟨H₀, by
    change R.zeroLieInclusion hI H₀ ∈ h
    rw [hH₀]
    exact (R.corootVector h α).property⟩
  have hvec : (S).IsCorootVector h₀ (res α) H := by
    intro X
    change -traceForm ((R.zeroLieInclusion hI H₀ : R.lieAlgebra) : A)
      ((ι X : R.lieAlgebra) : A) = (α (ι X)).im
    rw [hH₀]
    exact R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists (ι X)
  obtain ⟨K, _, hu⟩ := (S).existsUnique_isCorootVector
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI hh) (res α)
  have he := (hu _ ((S).isCorootVector_corootVector h₀ ⟨H, hvec⟩)).trans (hu H hvec).symm
  rw [he]
  exact Subtype.ext hH₀

/-- Restriction to the zero Cartan preserves the root pairing with every Cartan root. -/
theorem rootPairing_zeroCartanRootRestriction (hh : R.IsCartanSubalgebra h)
    (lam : h →ₗ[ℝ] ℂ) {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    (S).rootPairing h₀ (res lam) (res α) = R.rootPairing h lam α := by
  change (lam (ι ((S).corootVector h₀ (res α)))).im = _
  rw [R.zeroCartanInclusion_corootVector hI hh hα]
  rfl

/-- A parameter is regular if and only if its restriction to the zero Cartan is regular. -/
theorem isRegularParameter_zeroCartanRootRestriction_iff (hh : R.IsCartanSubalgebra h)
    (lam : h →ₗ[ℝ] ℂ) : (S).IsRegularParameter h₀ (res lam) ↔ R.IsRegularParameter h lam := by
  constructor
  · intro hreg α hα
    rw [← R.rootPairing_zeroCartanRootRestriction hI hh lam hα]
    exact hreg _ (R.isCartanRoot_zeroCartanRootRestriction hI hh hα)
  · intro hreg β hβ
    have hα := (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh β).mpr hβ
    rw [← R.zeroCartanRootRestriction_comp_projection hI hh β,
      R.rootPairing_zeroCartanRootRestriction hI hh lam hα]
    exact hreg _ hα

end Langlands.RealReductive.RealReductiveGroup
