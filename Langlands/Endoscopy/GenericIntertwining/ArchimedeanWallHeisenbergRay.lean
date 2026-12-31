import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergPresentation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeGrading

/-! # Two-weight rays of the angular unitary parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ArchimedeanFactors SmoothModel SmoothModel.WeylLift
open SmoothModel.WeylLift.CompactLabel ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open ArchimedeanClassical (component RelativeGrading)
open scoped Classical

namespace ArchimedeanFactors.WallSpectrum

/-- List the lower degree first on a two-term ray. All other lists are unchanged. -/
def orderPair (D : WallSpectrum) : WallSpectrum :=
  match D.terms with
  | [p,q] => if p.1 ≤ q.1 then D else ⟨[q,p]⟩
  | _ => D

variable (D : WallSpectrum)

theorem orderPair_perm : D.orderPair.terms.Perm D.terms := by
  rcases D with ⟨_ | ⟨p, _ | ⟨q, _ | ⟨r,rs⟩⟩⟩⟩
  all_goals try exact List.Perm.refl _
  by_cases h : p.1 ≤ q.1
  · simp [orderPair, h]
  · simp only [orderPair, ite_eq_right h]
    exact List.Perm.swap p q []

theorem orderPair_dual : D.dual.orderPair = D.orderPair.dual := by
  rcases D with ⟨_ | ⟨p, _ | ⟨q, _ | ⟨r,rs⟩⟩⟩⟩
  all_goals try rfl
  by_cases h : p.1 ≤ q.1 <;> simp [dual, orderPair, h]

theorem orderPair_density : D.orderPair.density = D.density := by
  funext z
  exact (D.orderPair_perm.map fun x => x.2.density ((x.1.val : ℂ) * z)).prod_eq

theorem orderPair_forward : D.orderPair.forward = D.forward := by
  funext z
  exact (D.orderPair_perm.map fun x => arthur x.2.grade ((x.1.val : ℂ) * z)).prod_eq

theorem orderPair_backward : D.orderPair.backward = D.backward := by
  funext z
  rw [backward, backward, ← orderPair_dual, orderPair_forward]

theorem orderPair_of_perm {p q : ℕ+ × WallBlock} (h : D.terms.Perm [p,q]) (hlt : p.1 < q.1) :
    D.orderPair = ⟨[p,q]⟩ := by
  cases D with
  | mk xs =>
    change xs.Perm [p,q] at h
    rcases List.perm_pair.mp h with rfl | rfl <;> simp [orderPair, hlt.le, not_le.mpr hlt]

end ArchimedeanFactors.WallSpectrum

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}

namespace SmoothModel.RootSpectrum

/-- Order the pairs of terms independently on each ray, preserving opposite duality. -/
def orderPairs (E : RootSpectrum S) : RootSpectrum S where
  axis := E.axis
  blocks α := (E.blocks α).orderPair
  nonzero := E.nonzero
  axis_neg := E.axis_neg
  blocks_neg α h := by rw [E.blocks_neg α h, WallSpectrum.orderPair_dual]

theorem TraceAxes.orderPairs {E : RootSpectrum S} (h : E.TraceAxes) : E.orderPairs.TraceAxes := h

end SmoothModel.RootSpectrum

namespace SmoothModel.Wall.Heisenberg

variable {n : ℕ} {L : Levi .linear n} {β : Weight n} {j k : CompactLabel S}
  {P : Path (Weight n)} (D : RelativeGrading j k P)
  (ht : Twist.unitary.Fits L) (φ : ClassicalAdjoint.Parameter L .unitary component)
  (hφ : φ.Bounded)

local notation "A" => φ.unitaryAngular
local notation "ha" => φ.unitaryAngular_bounded hφ
local notation "B" => fun γ => WallBlock.real 1 1 one_pos (blocks ht A ha γ)

/-- Fine spectrum with the standard character and zero radial parameters. -/
def fineSpectrum : RootSpectrum S := (D.spectrum B).orderPairs

theorem fineSpectrum_axes : (fineSpectrum D ht φ hφ).TraceAxes := (D.axes B).orderPairs

namespace WeightChain

variable (c : WeightChain L β)

include c in
theorem ne_double : β ≠ β + β := by
  intro h
  exact c.right_ne ((c.center c.i c.j).mp (c.first.trans h)).2

variable {α : Module.Dual ℝ S.splitPart}
  (hp : α ∈ (labeling S).pos (baseLabel S))
  (hf : D.weights.fibre α = {β, β + β}) (hd : D.degree (β + β) = 2 * D.degree β)

include hp hf hd in
theorem fine_positive : (fineSpectrum D ht φ hφ).blocks α =
    spectrum (D.degree β) (c.planeCharacter A).weight (c.central ht A ha).parity := by
  rw [← c.angular_spectrum ht φ hφ (D.degree β)]
  change ((D.spectrum B).blocks α).orderPair = _
  rw [RelativeGrading.spectrum, Path.Rays.graded_blocks _ _ _ hp]
  let b := fun γ => (D.degree γ, B γ)
  have h : (D.weights.fibre α).toList.Perm [β, β + β] := by
    rw [hf]
    simpa only [Finset.toList_singleton] using
      (Finset.toList_insert (a := β) (s := {β + β}) (by simpa using c.ne_double))
  have hlt : (b β).1 < (b (β + β)).1 := by
    change D.degree β < D.degree (β + β)
    rw [hd]
    change (D.degree β).val < 2 * (D.degree β).val
    rw [two_mul]
    exact lt_add_of_pos_right _ (D.degree β).pos
  have he := WallSpectrum.orderPair_of_perm (D.weights.spectrum b α)
    (p := b β) (q := b (β + β)) (h.map b) hlt
  refine he.trans ?_
  change WallSpectrum.real 1 1 one_pos
    [(D.degree β, blocks ht A ha β), (D.degree (β + β), blocks ht A ha (β + β))] = _
  rw [hd]

include hp hf hd in
theorem fine_negative : (fineSpectrum D ht φ hφ).blocks (-α) =
    spectrum (D.degree β) (-(c.planeCharacter A).weight) (c.central ht A ha).parity := by
  have hr := ((labeling S).chamber (baseLabel S)).subset hp
  rw [RootSpectrum.blocks_neg _ α hr, c.fine_positive D ht φ hφ hp hf hd, spectrum_dual]

end WeightChain
end SmoothModel.Wall.Heisenberg
end Langlands.Endoscopy.GenericIntertwining
