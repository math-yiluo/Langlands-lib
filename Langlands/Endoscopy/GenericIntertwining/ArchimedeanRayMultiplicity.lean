import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCharacter
import Langlands.LinearAlgebra.SubmoduleFinrank

/-! # Real inversion dimensions from the crossed rays -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Module
open scoped NNReal Classical

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

namespace WeylLift.CompactLabel

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
open private ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
open private finrank_rootSpace_neg from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation

variable (S) in
private def actualRoots : Finset (Dual ℝ S.splitPart) :=
  (show {β | S.IsRoot β}.Finite from S.finite_rootSpace_ne_bot.subset (fun _ h => h.2)).toFinset

private theorem mem_actualRoots (β : Dual ℝ S.splitPart) : β ∈ actualRoots S ↔ S.IsRoot β :=
  Set.Finite.mem_toFinset _

/-- Total number of real coordinates contributed by a normalized ray,
including all positive multiples that occur as restricted roots. -/
def rayMultiplicity (S : ParabolicPair R) (α : Dual ℝ S.splitPart) : ℕ :=
  ∑ β ∈ actualRoots S, if S.rootRay β = α then finrank ℝ (S.rootSpace β) else 0

theorem rayMultiplicity_neg (α : Dual ℝ S.splitPart) :
    rayMultiplicity S (-α) = rayMultiplicity S α := by
  have hn (β : Dual ℝ S.splitPart) (h : β ∈ actualRoots S) : -β ∈ actualRoots S :=
    (mem_actualRoots _).mpr (S.isRoot_neg ((mem_actualRoots _).mp h))
  unfold rayMultiplicity
  refine Finset.sum_bij' (fun β _ => -β) (fun β _ => -β) hn hn
    (fun β _ => neg_neg β) (fun β _ => neg_neg β) ?_
  intro β _
  have he : S.rootRay (-β) = -S.rootRay β := by simp [ParabolicPair.rootRay]
  rw [he, neg_eq_iff_eq_neg, finrank_rootSpace_neg]

variable (i j : CompactLabel S)

private theorem sum_rays :
    ∑ α ∈ (labeling S).crossings i j, rayMultiplicity S α =
    ∑ β ∈ (actualRoots S).filter (fun β => S.rootRay β ∈ (labeling S).crossings i j),
      finrank ℝ (S.rootSpace β) := by
  unfold rayMultiplicity
  rw [Finset.sum_comm, Finset.sum_filter]
  simp only [Finset.sum_ite_eq]

private theorem pull_mem {β : Dual ℝ j.pair.splitPart}
    (hβ : β ∈ (i.lift.ratio j.lift).inverseLift.inversions) :
    S.IsRoot (-j.lift.split.symm.dualMap β) ∧
      S.rootRay (-j.lift.split.symm.dualMap β) ∈ (labeling S).crossings i j := by
  have hr := S.isRoot_neg (j.lift.isRoot_split hβ.1.1)
  refine ⟨hr, ((labeling S).mem_crossings i j).mpr ⟨?_,?_⟩⟩
  · exact (i.lift.mem_positiveDirections hr).mpr (neg_pos.mpr hβ.2)
  · intro he
    have hn := neg_pos.mp ((j.lift.mem_positiveDirections hr).mp he)
    change β (j.lift.split.symm (j.lift.split j.pair.regularElement)) < 0 at hn
    rw [LinearEquiv.symm_apply_apply] at hn
    exact hβ.1.2.not_gt hn

private theorem push_mem {β : Dual ℝ S.splitPart} (hr : S.IsRoot β)
    (hβ : S.rootRay β ∈ (labeling S).crossings i j) :
    -j.lift.split.dualMap β ∈ (i.lift.ratio j.lift).inverseLift.inversions := by
  obtain ⟨ha,hb⟩ := ((labeling S).mem_crossings i j).mp hβ
  have hj : j.pair.IsRoot (j.lift.split.dualMap β) := j.lift.inverseLift.isRoot_split hr
  refine ⟨⟨j.pair.isRoot_neg hj, neg_pos.mpr ?_⟩, ?_⟩
  · exact (j.pair.isRoot_apply_regularElement_ne_zero hj).lt_or_gt.resolve_right
      (fun hp => hb ((j.lift.mem_positiveDirections hr).mpr hp))
  · change -(β (j.lift.split (j.lift.split.symm (i.lift.split i.pair.regularElement)))) < 0
    rw [LinearEquiv.apply_symm_apply]
    exact neg_neg_of_pos ((i.lift.mem_positiveDirections hr).mp ha)

/-- The dimension of a ratio chart is the sum of the multiplicities of its
crossed rays in the common split dual. -/
theorem finrank_ratio : finrank ℝ (i.lift.ratio j.lift).reverseSpace =
    ∑ α ∈ (labeling S).crossings i j, rayMultiplicity S α := by
  let w := i.lift.ratio j.lift
  have he : w.reverseSpace = ⨆ β ∈ w.inverseLift.inversions_finite.toFinset,
      j.pair.rootSpace β := by
    simp only [w.reverseSpace_eq_biSup, Set.Finite.mem_toFinset]
  rw [he, Langlands.Plancherel.finrank_biSup_eq_sum j.pair.iSupIndep_rootSpace, sum_rays]
  refine Finset.sum_bij' (fun β _ => -j.lift.split.symm.dualMap β)
    (fun β _ => -j.lift.split.dualMap β) ?_ ?_ ?_ ?_ ?_
  · intro β hb
    rw [Finset.mem_filter, mem_actualRoots]
    exact pull_mem i j (w.inverseLift.inversions_finite.mem_toFinset.mp hb)
  · intro β hb
    rw [Finset.mem_filter, mem_actualRoots] at hb
    exact w.inverseLift.inversions_finite.mem_toFinset.mpr (push_mem i j hb.1 hb.2)
  · intro β _
    rw [map_neg, neg_neg]
    ext X
    change β (j.lift.split.symm (j.lift.split X)) = β X
    rw [LinearEquiv.symm_apply_apply]
  · intro β _
    rw [map_neg, neg_neg]
    ext X
    change β (j.lift.split (j.lift.split.symm X)) = β X
    rw [LinearEquiv.apply_symm_apply]
  · intro β _
    rw [finrank_rootSpace_neg]
    exact ((ambientAdjoint R j.lift.rep⁻¹).ofSubmodules _ _ (rootSpace_transport j.lift β)).finrank_eq

end WeylLift.CompactLabel

namespace RootSpectrum

variable (D : RootSpectrum S) {r : ℝ≥0}

/-- One volume comparison per oriented ray in the initial Levi suffices. -/
def RayVolumes (r : ℝ≥0) : Prop :=
  ∀ α ∈ S.rootDirections.roots, (D.blocks α).volumeRatio = (r : ℝ) ^ rayMultiplicity S α

theorem rayVolumes_of_positive
    (h : ∀ α ∈ S.rootDirections.roots, 0 < α S.regularElement →
      (D.blocks α).volumeRatio = (r : ℝ) ^ rayMultiplicity S α) : D.RayVolumes r := by
  intro α ha
  by_cases hp : 0 < α S.regularElement
  · exact h α ha hp
  have hn : α S.regularElement < 0 := by
    obtain ⟨β,hβ,rfl⟩ := ha
    exact lt_of_le_of_ne (le_of_not_gt hp) (fun hz => by
      have he := S.rootRay_abs hβ
      simp [hz] at he)
  have hv := h (-α) (S.rootDirections.neg ha) (neg_pos.mpr hn)
  rw [D.blocks_neg α ha, rayMultiplicity_neg] at hv
  simpa only [WallSpectrum.volumeRatio, WallSpectrum.dual, List.map_map, Function.comp_def,
    WallBlock.dual_volumeRatio] using hv

theorem volumeMatch_of_rayVolumes (h : D.RayVolumes r) : D.VolumeMatch r := by
  intro X Y α ha _ he
  have hf := ((labeling S).crossings_cross (chamber X) (chamber Y) ha he).1
  rw [finrank_ratio, hf, Finset.sum_singleton]
  exact h α (((labeling S).chamber _).subset ha)

/-- The full scalar product picks up the inverse change of volume, pointwise
in the parameter, including for nonreduced restricted root systems. -/
theorem scalar_standard (h : D.RayVolumes r) (i j : CompactLabel S) (t : i.pair.ComplexDual) :
    (r : ℂ) ^ finrank ℝ (i.lift.ratio j.lift).reverseSpace * D.multiplier.scalar i j t =
      D.standard.multiplier.scalar i j t := by
  rw [finrank_ratio, ← Finset.prod_pow_eq_pow_sum]
  simp only [multiplier, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro α ha
  have hv := h α (((labeling S).chamber i).subset (((labeling S).mem_crossings i j).mp ha).1)
  have he : (r : ℂ) ^ rayMultiplicity S α = ((D.blocks α).volumeRatio : ℂ) := by
    rw [hv, Complex.ofReal_pow]
  rw [he, WallSpectrum.forward_standard]
  rfl

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
