import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeGrading

/-! # Pinned multipliers as products over the signed weight path -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RelativeGrading

open Langlands.RealReductive LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ArchimedeanFactors SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical Pointwise

universe u v

variable {n : ℕ} {P : Path (Weight n)}

/-- The factor of a signed weight, with the dual block on the negative side. -/
def signedPinned (P : Path (Weight n)) (B : Weight n → WallBlock) (s : Weight n →+ ℂ)
    (β : Weight n) : ℂ :=
  let b := if β ∈ P.P₁ then B β else (B (-β)).dual
  (b.grade.inverseArthur (s β))⁻¹

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {j k : CompactLabel S} (D : RelativeGrading j k P)
  (B : Weight n → WallBlock) (s : Weight n →+ ℂ) (t : S.ComplexDual)
  (he : ∀ β ∈ P.support,
    ((D.degree β).val : ℂ) * t ((D.spectrum B).axis (D.weights.dir β)) = s β)

local notation "b₀" => fun β => (D.degree β, B β)

include he in
private theorem pinned_pos {α : Module.Dual ℝ S.splitPart}
    (ha : α ∈ (labeling S).pos (baseLabel S)) :
    ((D.spectrum B).blocks α).pinned (t ((D.spectrum B).axis α)) =
      D.weights.group (signedPinned P B s) α := by
  have hb : (D.spectrum B).blocks α = D.weights.spectrum b₀ α :=
    D.weights.graded_blocks b₀ D.scale ha
  rw [hb, D.weights.spectrum_pinned]
  refine Finset.prod_congr rfl fun β hβ => ?_
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hβ
  have hp := (D.weights.start β hs).mpr (hd.symm ▸ ha)
  have hx := he β hs
  rw [hd] at hx
  simp only [signedPinned, ite_eq_left hp, hx]

include he in
private theorem pinned_neg {α : Module.Dual ℝ S.splitPart}
    (ha : α ∈ (labeling S).pos (baseLabel S)) :
    ((D.spectrum B).blocks (-α)).pinned (t ((D.spectrum B).axis (-α))) =
      D.weights.group (signedPinned P B s) (-α) := by
  have hr := ((labeling S).chamber (baseLabel S)).subset ha
  have hb : (D.spectrum B).blocks α = D.weights.spectrum b₀ α :=
    D.weights.graded_blocks b₀ D.scale ha
  rw [(D.spectrum B).blocks_neg α hr, hb, (D.spectrum B).axis_neg α hr,
    map_neg, D.weights.group_neg, WallSpectrum.pinned, WallSpectrum.dual, List.map_map,
    D.weights.spectrum_prod]
  refine Finset.prod_congr rfl fun β hβ => ?_
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hβ
  have hp := (D.weights.start β hs).mpr (hd.symm ▸ ha)
  have hn : -β ∉ P.P₁ :=
    fun h => Finset.disjoint_left.mp P.disj₁ hp (Finset.mem_neg'.mpr h)
  have hx := he β hs
  rw [hd] at hx
  simp only [Function.comp_apply, signedPinned, ite_eq_right hn, neg_neg, map_neg, mul_neg, hx]

include he in
theorem pinned_group {α : Module.Dual ℝ S.splitPart} (hr : α ∈ S.rootDirections.roots) :
    ((D.spectrum B).blocks α).pinned (t ((D.spectrum B).axis α)) =
      D.weights.group (signedPinned P B s) α := by
  by_cases ha : α ∈ (labeling S).pos (baseLabel S)
  · exact D.pinned_pos B s t he ha
  have hn := (((labeling S).chamber (baseLabel S)).neg_mem hr).mpr ha
  simpa only [neg_neg] using D.pinned_neg B s t he hn

include he in
theorem direction_product (q : Module.Dual ℝ S.splitPart → ℂˣ) (i l : CompactLabel S) :
    directionMultiplier ((D.spectrum B).pinnedFactor q) i l (i.lift.parameter t) =
      ((∏ α ∈ (labeling S).crossings i l, q α : ℂˣ) : ℂ) *
        ∏ α ∈ (labeling S).crossings i l, D.weights.group (signedPinned P B s) α := by
  rw [directionMultiplier_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα => ?_
  have hr := ((labeling S).chamber i).subset (((labeling S).mem_crossings i l).mp hα).1
  rw [RootSpectrum.pinnedFactor, D.pinned_group B s t he hr]

variable {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {x : L.splitCenter} {c : Weight n → L.splitCenter} {A T : Path (Lattice n)}
  (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hT : ClassicalFold.Realizes L M N p q A T)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (hp : L.Relative M p) (hq : M.Relative N q) (lam : Lattice n → ℂˣ)

local notation "F" => RootSpectrum.pinnedFactor (D.spectrum B) (D.constants L lam)

include hP hT hL hM hN hp hq he in
theorem pinned_products :
    directionMultiplier F (baseLabel S) j ((baseLabel S).lift.parameter t) =
      ((∏ α ∈ T.first, (lam α)⁻¹ : ℂˣ) : ℂ) * (∏ β ∈ P.first, signedPinned P B s β) ∧
    directionMultiplier F j k (j.lift.parameter t) =
      ((∏ α ∈ T.second, (lam α)⁻¹ : ℂˣ) : ℂ) * (∏ β ∈ P.second, signedPinned P B s β) ∧
    directionMultiplier F (baseLabel S) k ((baseLabel S).lift.parameter t) =
      ((∏ α ∈ T.direct, (lam α)⁻¹ : ℂˣ) : ℂ) * (∏ β ∈ P.direct, signedPinned P B s β) := by
  obtain ⟨h₁,h₂,h₃⟩ := D.constants_products hP hT hL hM hN hp hq lam
  simp only [D.direction_product B s t he, h₁, h₂, h₃, D.weights.prod_first,
    D.weights.prod_second, D.weights.prod_direct, and_self]

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RelativeGrading
