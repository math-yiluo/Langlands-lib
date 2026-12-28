import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPathRays
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTraceAxes

/-! # Graded wall spectra from signed indices -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive
open scoped Classical

namespace Langlands.Endoscopy.GenericIntertwining

open ArchimedeanFactors SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel

namespace LiftScalar.Path.Rays

variable {V W ι : Type*} [AddCommGroup V] [DecidableEq V]
  [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  {P : Path V} {C : Φ.Labeling ι} {i j k : ι}
  (d : P.Rays C i j k) (b : V → ℕ+ × WallBlock)

/-- Each index contributes one graded block to its direction. -/
def spectrum (α : W) : WallSpectrum := ⟨(d.fibre α).toList.map b⟩

theorem spectrum_prod {M : Type*} [CommMonoid M] (α : W) (f : ℕ+ × WallBlock → M) :
    ((d.spectrum b α).terms.map f).prod = d.group (fun β => f (b β)) α := by
  simp only [spectrum, List.map_map, Finset.prod_map_toList, group, Function.comp_def]

theorem spectrum_det (α : W) :
    (d.spectrum b α).detMinusOne = d.group (fun β => (b β).2.detMinusOne) α :=
  d.spectrum_prod b α fun x => x.2.detMinusOne

theorem spectrum_pinned (α : W) (z : ℂ) :
    (d.spectrum b α).pinned z = d.group
      (fun β => ((b β).2.grade.inverseArthur (((b β).1.val : ℂ) * z))⁻¹) α :=
  d.spectrum_prod b α fun x => (x.2.grade.inverseArthur ((x.1.val : ℂ) * z))⁻¹

theorem spectrum_scales (h : ∀ β ∈ P.P₁, (b β).2.SelfDualScale) {α : W}
    (ha : α ∈ C.pos i) : (d.spectrum b α).SelfDualScales := by
  intro x hx
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hβ)
  exact h β ((d.start β hm).mpr (he.symm ▸ ha))

end LiftScalar.Path.Rays

open LiftScalar

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {j k : CompactLabel S}
  {V U : Type*} [AddCommGroup V] [DecidableEq V] [AddCommGroup U] [DecidableEq U]
  {P : Path V} {T : Path U}

namespace LiftScalar.Path.Rays

variable (d : P.Rays (labeling S) (baseLabel S) j k) (b : V → ℕ+ × WallBlock)
  (u : Module.Dual ℝ S.splitPart → ℝˣ)

/-- Use the specified degrees on the initial positive side and duality on the other. -/
def graded : RootSpectrum S := RootSpectrum.graded S u (d.spectrum b)

theorem graded_blocks {α : Module.Dual ℝ S.splitPart}
    (ha : α ∈ (labeling S).pos (baseLabel S)) :
    (d.graded b u).blocks α = d.spectrum b α := by
  have hp : 0 < α S.regularElement := ha.2
  exact ite_eq_left hp

theorem graded_scales (h : ∀ β ∈ P.P₁, (b β).2.SelfDualScale) :
    (d.graded b u).ReturnScales (baseLabel S) j k := by
  intro α ha
  have hp := (((labeling S).mem_returns (baseLabel S) j k).mp ha).1.1
  rw [d.graded_blocks b u hp]
  exact d.spectrum_scales b h hp

theorem graded_returnScalar (r : T.Rays (labeling S) (baseLabel S) j k)
    (f : U → ℂˣ) (g : V → ℂˣ) (h : ∀ β ∈ P.returning, (b β).2.detMinusOne = g β) :
    (d.graded b u).returnScalar (r.group f) (baseLabel S) j k =
      (∏ z ∈ T.returning, f z * f (-z)) * ∏ β ∈ P.returning, g β := by
  rw [RootSpectrum.returnScalar, Finset.prod_mul_distrib, r.prod_pairs]
  apply congrArg (_ * ·)
  refine Eq.trans ?_ ((d.prod_returning (fun β => (b β).2.detMinusOne)).trans
    (Finset.prod_congr rfl h))
  refine Finset.prod_congr rfl fun α ha => ?_
  have hp := (((labeling S).mem_returns (baseLabel S) j k).mp ha).1.1
  rw [d.graded_blocks b u hp, d.spectrum_det]

end LiftScalar.Path.Rays
end Langlands.Endoscopy.GenericIntertwining
