import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Mathlib.GroupTheory.CosetCover

/-! # Restriction of roots to a standard face -/

noncomputable section

open Langlands.Shimura Module
open scoped BigOperators

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair.StandardFace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R} (h : P₀.StandardFace P)

/-- Restriction of a real root functional from the minimal split part to the face. -/
def restrictRoot (α : Module.Dual ℝ P₀.splitPart) : Module.Dual ℝ P.splitPart :=
  α.comp h.inclusion

@[simp]
theorem restrictRoot_apply (α : Module.Dual ℝ P₀.splitPart) (H : P.splitPart) :
    h.restrictRoot α H = α (h.inclusion H) :=
  rfl

theorem rootSpace_le_restricted (α : Module.Dual ℝ P₀.splitPart) :
    P₀.rootSpace α ≤ P.rootSpace (h.restrictRoot α) := by
  intro X hX
  obtain ⟨hl, he⟩ := P₀.mem_rootSpace.mp hX
  exact P.mem_rootSpace.mpr ⟨hl, fun H => he (h.inclusion H)⟩

/-- The root space for a face weight is the sum of the root spaces restricting to it. -/
theorem rootSpace_eq_iSup_restrictRoot (β : Module.Dual ℝ P.splitPart) :
    P.rootSpace β =
      ⨆ (α : Module.Dual ℝ P₀.splitPart) (_ : h.restrictRoot α = β), P₀.rootSpace α := by
  classical
  let bad : Set (Module.Dual ℝ P₀.splitPart) :=
    {α | P₀.rootSpace α ≠ ⊥ ∧ h.restrictRoot α ≠ β}
  have : Finite bad := (P₀.finite_rootSpace_ne_bot.subset fun _ hα => hα.1).to_subtype
  have hsep : ∃ T : P.splitPart, ∀ α : bad, (h.restrictRoot α.val - β) T ≠ 0 := by
    by_contra! hfail
    have hcover : ⋃ α : bad, (LinearMap.ker (h.restrictRoot α.val - β) : Set P.splitPart) =
        Set.univ := Set.eq_univ_of_forall fun T => by
      obtain ⟨α, ha⟩ := hfail T
      exact Set.mem_iUnion.mpr ⟨α, LinearMap.mem_ker.mpr ha⟩
    obtain ⟨α, ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
    exact α.property.2 (sub_eq_zero.mp (LinearMap.ker_eq_top.mp ha))
  obtain ⟨T, hT⟩ := hsep
  have he : P.rootSpace β ≤ R.lieAlgebra.toSubmodule ⊓ (adOp (T : 𝔸)).eigenspace (β T) := by
    intro X hX
    obtain ⟨hl, hk⟩ := P.mem_rootSpace.mp hX
    exact ⟨hl, Module.End.mem_eigenspace_iff.mpr (hk T)⟩
  change P.rootSpace β ≤
      R.lieAlgebra.toSubmodule ⊓ (adOp (h.inclusion T : 𝔸)).eigenspace (β T) at he
  rw [P₀.lieAdEigenspace_eq_iSup_rootSpace] at he
  refine le_antisymm (he.trans (iSup₂_le fun α ha => ?_)) ?_
  · by_cases hb : P₀.rootSpace α = ⊥
    · rw [hb]
      exact bot_le
    · have hre : h.restrictRoot α = β := by
        by_contra hn
        exact hT ⟨α, hb, hn⟩ (by change α (h.inclusion T) - β T = 0; rw [ha, sub_self])
      exact le_iSup₂ (f := fun a (_ : h.restrictRoot a = β) => P₀.rootSpace a) α hre
  · exact iSup₂_le fun α ha => ha ▸ h.rootSpace_le_restricted α

theorem restrictRoot_eq_zero_of_apply_regularElement_eq_zero
    {α : Module.Dual ℝ P₀.splitPart} (hα : P₀.IsRoot α)
    (hzero : α (h.inclusion P.regularElement) = 0) : h.restrictRoot α = 0 := by
  obtain ⟨X, hX, hX0⟩ := (P₀.rootSpace α).ne_bot_iff.mp hα.2
  obtain ⟨hXg, hXα⟩ := P₀.mem_rootSpace.mp hX
  have hc : Commute P.regular X := by
    have he := hXα (h.inclusion P.regularElement)
    rw [hzero, zero_smul] at he
    change P.regular * X - X * P.regular = 0 at he
    exact sub_eq_zero.mp he
  ext H
  have hcomm := P.regular_spec X hXg hc H H.property
  exact (smul_eq_zero.mp ((hXα (h.inclusion H)).symm.trans (sub_eq_zero.mpr hcomm))).resolve_right hX0

/-- A positive root of the minimal pair restricts to zero or to a positive face root. -/
theorem restrictRoot_eq_zero_or_mem_positiveRoots {α : Module.Dual ℝ P₀.splitPart}
    (hα : α ∈ P₀.positiveRoots) : h.restrictRoot α = 0 ∨ h.restrictRoot α ∈ P.positiveRoots := by
  rcases (h.regular_mem α hα).eq_or_lt with he | hp
  · exact Or.inl (h.restrictRoot_eq_zero_of_apply_regularElement_eq_zero hα.1 he.symm)
  · right
    have hne : h.restrictRoot α ≠ 0 := fun hzero =>
      hp.ne' (DFunLike.congr_fun hzero P.regularElement)
    exact ⟨⟨hne, fun hb => hα.1.2 (le_bot_iff.mp ((h.rootSpace_le_restricted α).trans_eq hb))⟩,
      hp⟩

private theorem mem_positiveRoots_of_restrictRoot {α : Module.Dual ℝ P₀.splitPart}
    {β : Module.Dual ℝ P.splitPart} (hβ : β ∈ P.positiveRoots)
    (hα : P₀.rootSpace α ≠ ⊥) (hre : h.restrictRoot α = β) : α ∈ P₀.positiveRoots := by
  have hv : 0 < α (h.inclusion P.regularElement) := by
    change 0 < h.restrictRoot α P.regularElement
    rw [hre]
    exact hβ.2
  have ha : P₀.IsRoot α := ⟨fun hzero => hv.ne' (by simp [hzero]), hα⟩
  rcases lt_or_gt_of_ne (P₀.isRoot_apply_regularElement_ne_zero ha) with hneg | hpos
  · have hh := h.regular_mem (-α) ⟨P₀.isRoot_neg ha, by simpa using hneg⟩
    change 0 ≤ (-α) (h.inclusion P.regularElement) at hh
    exact (hv.not_ge (by simpa using hh)).elim
  · exact ⟨ha, hpos⟩

/-- The finite fibre of positive roots lying over a weight of the face split part. -/
def positiveRootFiber (β : Module.Dual ℝ P.splitPart) : Finset (Module.Dual ℝ P₀.splitPart) := by
  classical
  exact P₀.positiveRoots_finite.toFinset.filter fun α => h.restrictRoot α = β

@[simp]
theorem mem_positiveRootFiber {α : Module.Dual ℝ P₀.splitPart} {β : Module.Dual ℝ P.splitPart} :
    α ∈ h.positiveRootFiber β ↔ α ∈ P₀.positiveRoots ∧ h.restrictRoot α = β := by
  classical
  simp [positiveRootFiber]

theorem rootSpace_eq_biSup_positiveRootFiber {β : Module.Dual ℝ P.splitPart}
    (hβ : β ∈ P.positiveRoots) :
    P.rootSpace β = ⨆ α ∈ h.positiveRootFiber β, P₀.rootSpace α := by
  rw [h.rootSpace_eq_iSup_restrictRoot]
  refine le_antisymm (iSup₂_le fun α hre => ?_) (iSup₂_le fun α hα => ?_)
  · by_cases hb : P₀.rootSpace α = ⊥
    · rw [hb]
      exact bot_le
    · exact le_biSup P₀.rootSpace (h.mem_positiveRootFiber.mpr
        ⟨h.mem_positiveRoots_of_restrictRoot hβ hb hre, hre⟩)
  · exact le_iSup₂ (f := fun a (_ : h.restrictRoot a = β) => P₀.rootSpace a) α
      (h.mem_positiveRootFiber.mp hα).2

theorem mem_positiveRoots_iff_exists_restrictRoot {β : Module.Dual ℝ P.splitPart} :
    β ∈ P.positiveRoots ↔
      β ≠ 0 ∧ ∃ α ∈ P₀.positiveRoots, h.restrictRoot α = β := by
  constructor
  · intro hβ
    have hn : (h.positiveRootFiber β).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      apply hβ.1.2
      rw [h.rootSpace_eq_biSup_positiveRootFiber hβ, hn]
      simp
    obtain ⟨α, ha⟩ := hn
    exact ⟨hβ.1.1, α, h.mem_positiveRootFiber.mp ha⟩
  · rintro ⟨hne, α, ha, rfl⟩
    exact (h.restrictRoot_eq_zero_or_mem_positiveRoots ha).resolve_left hne

/-- The multiplicities of positive roots add along each nonzero restriction fibre. -/
theorem finrank_rootSpace_eq_sum_positiveRootFiber {β : Module.Dual ℝ P.splitPart}
    (hβ : β ∈ P.positiveRoots) :
    finrank ℝ (P.rootSpace β) =
      ∑ α ∈ h.positiveRootFiber β, finrank ℝ (P₀.rootSpace α) := by
  let S := h.positiveRootFiber β
  have hind : iSupIndep fun α : S => P₀.rootSpace α :=
    P₀.iSupIndep_rootSpace.comp Subtype.val_injective
  have hid (V : Submodule ℝ 𝔸) : Set.MapsTo (LinearMap.id : Module.End ℝ 𝔸) V V :=
    fun _ hx => hx
  have htrace := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup S hind
    (fun α => hid (P₀.rootSpace α)) (P.rootSpace β)
    (h.rootSpace_eq_biSup_positiveRootFiber hβ) (hid (P.rootSpace β))
  have hId (V : Submodule ℝ 𝔸) : (LinearMap.id : Module.End ℝ 𝔸).restrict (hid V) =
      LinearMap.id := LinearMap.ext fun _ => Subtype.ext rfl
  simp only [hId, LinearMap.trace_id, ← Nat.cast_sum] at htrace
  exact_mod_cast htrace

/-- The half-sum of positive roots, with multiplicities, restricts to the half-sum
for the face. -/
theorem restrictRoot_rho : h.restrictRoot P₀.rho = P.rho := by
  classical
  ext H
  rw [h.restrictRoot_apply, P₀.rho_apply, P.rho_apply]
  congr 1
  let S₀ := P₀.positiveRoots_finite.toFinset
  let S := P.positiveRoots_finite.toFinset
  let S' := S₀.filter fun α => h.restrictRoot α ≠ 0
  let w (α : Module.Dual ℝ P₀.splitPart) :=
    (finrank ℝ (P₀.rootSpace α) : ℝ) * h.restrictRoot α H
  have hmaps : ∀ α ∈ S', h.restrictRoot α ∈ S := by
    intro α hα
    obtain ⟨ha, hne⟩ := Finset.mem_filter.mp hα
    have hor := h.restrictRoot_eq_zero_or_mem_positiveRoots
      (P₀.positiveRoots_finite.mem_toFinset.mp ha)
    exact P.positiveRoots_finite.mem_toFinset.mpr (hor.resolve_left hne)
  change ∑ α ∈ S₀, w α = ∑ β ∈ S, (finrank ℝ (P.rootSpace β) : ℝ) * β H
  calc
    ∑ α ∈ S₀, w α = ∑ α ∈ S', w α := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro α ha hnot
      have hzero : h.restrictRoot α = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨ha, hne⟩)
      change (finrank ℝ (P₀.rootSpace α) : ℝ) * h.restrictRoot α H = 0
      rw [hzero, LinearMap.zero_apply, mul_zero]
    _ = ∑ β ∈ S, ∑ α ∈ S'.filter (fun α => h.restrictRoot α = β), w α :=
      (Finset.sum_fiberwise_of_maps_to hmaps w).symm
    _ = ∑ β ∈ S, (finrank ℝ (P.rootSpace β) : ℝ) * β H := by
      apply Finset.sum_congr rfl
      intro β hβ
      have hp := P.positiveRoots_finite.mem_toFinset.mp hβ
      have hf : S'.filter (fun α => h.restrictRoot α = β) = h.positiveRootFiber β := by
        ext α
        simp only [S', S₀, Finset.mem_filter, h.mem_positiveRootFiber,
          P₀.positiveRoots_finite.mem_toFinset]
        exact ⟨fun ha => ⟨ha.1.1, ha.2⟩,
          fun ha => ⟨⟨ha.1, fun hzero => hp.1.1 (ha.2.symm.trans hzero)⟩, ha.2⟩⟩
      rw [hf, h.finrank_rootSpace_eq_sum_positiveRootFiber hp, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α ha => by
        change (finrank ℝ (P₀.rootSpace α) : ℝ) * h.restrictRoot α H = _
        rw [(h.mem_positiveRootFiber.mp ha).2]

end Langlands.RealReductive.ParabolicPair.StandardFace
