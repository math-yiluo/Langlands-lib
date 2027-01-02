import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergEigenspaces
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayPlane

/-! # Full ray spaces for the two logarithmic ranges -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint ClassicalForm
open ArchimedeanClassical WeylLift WeylLift.CompactLabel
open scoped Classical Pointwise _root_.Matrix
open private plane_support center_support from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergSupport
open private RootBases.dagger_ray from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] Kind.dim

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} (T : Triple n) {L : Levi .linear n} {S : ParabolicPair (unitaryReal n)}
  (J : RootModel L S) (hs : RootModel.SplitShape L S) (ht : Twist.unitary.Fits L)
  (hl : Function.Injective L.level)

/-- The oriented direction of the whole upper Heisenberg subgroup. -/
def direction (S : ParabolicPair (unitaryReal n)) := S.rootRay (T.shortRoot S)

local notation "ω" => fun a => restrict L (axis a)

include ht hl in
private theorem position (k l : Fin n) (r : ℝ) (hr : 0 < r)
    (he : ∀ y ∈ L.splitCenter, (y k : ℝ) - y l = r * y T.i) : T.support k l := by
  have hv : ∀ y, ((ω k y : ℤ) : ℝ) - ω l y = r * ω T.i y := by
    intro y
    by_cases hy : y ∈ L.splitCenter
    · rw [axis_eval _ hy, axis_eval _ hy, axis_eval _ hy, he y hy]
    · simp [restrict, hy]
  have h := hv (axis T.i - axis T.i.rev)
  rw [test_axis ht hl T.ne_rev, test_axis ht hl T.ne_rev, test_axis ht hl T.ne_rev,
    ite_eq_left rfl, Int.cast_one, mul_one] at h
  have h12 : r = 1 ∨ r = 2 := by
    split_ifs at h <;> norm_num at h <;> first | tauto | linarith
  rcases h12 with rfl | rfl
  · have heq : ω k - ω l = ω T.i := by
      funext y
      have hy := hv y
      rw [one_mul] at hy
      rw [Pi.sub_apply]
      exact_mod_cast hy
    rcases (plane_support ht hl T.ne_rev T.fixed k l).mp heq with p | p
    · exact .inl p
    · exact .inr (.inl p)
  · have heq : ω k - ω l = ω T.i + ω T.i := by
      funext y
      have hy := hv y
      rw [two_mul] at hy
      rw [Pi.sub_apply, Pi.add_apply]
      exact_mod_cast hy
    exact .inr (.inr ((center_support ht hl T.ne_rev k l).mp heq))

include J hs ht hl in
theorem range_upper : LinearMap.range T.upper = S.raySpace (T.direction S) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact T.upper_mem_raySpace J hs ht hl x
  refine iSup₂_le fun γ hγ X hx => ?_
  obtain ⟨hg, he⟩ := S.mem_rayRoots.mp hγ
  have hm := (S.mem_rootSpace.mp hx).1
  refine (T.mem_range_upper _).mpr ⟨hm, fun k l hkl => ?_⟩
  have hp := S.rootRay_factor_pos hg
  have hq := S.rootRay_factor_pos (T.short_isRoot J hs ht hl)
  refine T.position ht hl k l _ (div_pos hq hp) ?_
  intro y hy
  have h := LinearMap.congr_fun he (J.matrices.eval y)
  rw [direction, ParabolicPair.rootRay, ParabolicPair.rootRay, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, T.shortRoot_eval J hy,
    (mem_root_iff J hs hm).mp hx k l hkl y hy] at h
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne', mul_comm]
  exact h

private theorem neg_star_mem {α : Module.Dual ℝ S.splitPart} {X : Mat n}
    (h : X ∈ S.raySpace α) : -Xᴴ ∈ S.raySpace (-α) := by
  apply Submodule.neg_mem
  exact RootBases.dagger_ray h

include J hs ht hl in
theorem range_lower : LinearMap.range T.lower = S.raySpace (-T.direction S) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [T.lower_apply]
    exact neg_star_mem (T.upper_mem_raySpace J hs ht hl x)
  · intro X hX
    have h := neg_star_mem hX
    rw [neg_neg, ← T.range_upper J hs ht hl] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by rw [T.lower_apply, hx]; simp⟩

open ClassicalForm.MatrixFrame

variable {F : ClassicalTits.Frame .linear n ℂ (QuasiSplitUnitary.groupOf Complex.conjAe n)}

include J hs ht hl in
/-- A crossing in the triple direction carries the two prescribed Heisenberg frames. -/
theorem chart_crossing (A : EntryFrame S (read unitaryWeight)) (hf : ∀ g, F.read g = g.val.val)
    {X Y : S.splitPart} {α : Module.Dual ℝ S.splitPart}
    (hp : α ∈ (labeling S).pos (chamber X))
    (he : (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α)
    (hd : α = T.direction S) {H : (chamber X).pair.splitPart}
    (hH : (H : Mat n) = ArchimedeanClassical.splitMatrix .linear ℂ (axis T.i - axis T.i.rev)) :
    Nonempty (CoordinateChart F A.bases (chamber X).lift (chamber Y).lift H T.i T.j) := by
  obtain ⟨h₁, h₂⟩ := crossing_spaces hp he
  rw [hd] at h₁ h₂
  exact T.chart_of_ranges A rfl rfl hf hH ((T.range_lower J hs ht hl).trans h₁.symm)
    ((T.range_upper J hs ht hl).trans h₂.symm)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple
