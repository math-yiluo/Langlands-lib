import Langlands.Endoscopy.GeometricTransfer.KBoundedInverse
import Langlands.Endoscopy.GeometricTransfer.RayBound
import Langlands.Endoscopy.GeometricTransfer.RayInversion

/-! # Inversion along real rays with pointwise character separation -/

noncomputable section
open Filter Asymptotics
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E) (U : ∀ e, Set (Z.upper e).orbital.X)

/-- A finite family of target rays allowing a different square submatrix and
column enumeration at each sufficiently small positive parameter. -/
structure CharacterRay (v : (KOrbital.invariant C).Ray) where
  J : Type
  [finite : Fintype J]
  e : J → Z.E
  q : ∀ j, (Z.upper (e j)).orbital.Ray
  «over» : ∀ j, (q j).Over (U (e j))
  δ : ∀ j, ℝ → (Z.rows R (e j)).regular
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (δ j t).val = (q j).point t
  root : J → ℂˣ
  determinant : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j r, Z.inRow R ⟨e j, δ j t⟩ r →
    (root j : ℂ) = Z.rowRoot R ⟨e j, δ j t⟩ r
  shifts : ∀ᶠ t in 𝓝[>] (0 : ℝ), Z.HasShifts R (fun j => ⟨e j, δ j t⟩) (v.point t)
  index : ∃ n : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), columnIndex C (v.point t) ≤ n
  factor : ∀ j, RealRoot.InverseBounded (fun t => Z.rowFactor R ⟨e j, δ j t⟩ (v.point t))

attribute [instance] CharacterRay.finite
variable {Z R U} {v : (KOrbital.invariant C).Ray} (D : Z.CharacterRay R U v)
  (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)
  (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)

namespace CharacterRay

def row (t : ℝ) (j : D.J) : Z.RegularRow R := ⟨D.e j, D.δ j t⟩

def Good (t : ℝ) (w : D.J → ℂ) : Prop :=
  (∀ j, ‖w j‖ ≤ Z.inverseBound R (D.row t) (v.point t) D.root j) ∧
    Z.Recovers R (D.row t) (v.point t) w

/-- Choose the whole inverse row at once, independently of the test function. -/
def weight (j : D.J) (t : ℝ) : ℂ :=
  if h : ∃ w, D.Good t w then h.choose j else 0

theorem good : ∀ᶠ t in 𝓝[>] (0 : ℝ), D.Good t (fun j => D.weight j t) := by
  filter_upwards [D.shifts, D.determinant] with t hs hr
  have h : ∃ w, D.Good t w := hs.boundedInverse hr
  simp only [weight, dite_eq_left h]
  exact h.choose_spec

private theorem norm_le {k n : ℕ} (h : k ≤ n) (x y : ℂ) :
    ‖(k : ℂ) * x * y‖ ≤ ‖(n : ℂ) * x * y‖ := by
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (norm_nonneg _)) (norm_nonneg _)

theorem bound (j : D.J) : D.weight j =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
  obtain ⟨n, hn⟩ := D.index
  obtain ⟨b, hb⟩ := isBigO_iff.mp ((D.factor j).weight ((n : ℂ) * (D.root j : ℂ)⁻¹))
  refine isBigO_iff.mpr ⟨b, ?_⟩
  filter_upwards [D.good, hn, hb] with t hw hi ht
  exact (hw.1 j).trans ((norm_le hi (D.root j : ℂ)⁻¹
    (Z.rowFactor R (D.row t j) (v.point t))⁻¹).trans ht)

include ht in
theorem formula (x : KOrbital.I C) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (KOrbital.invariant C).tests.eval (v.point t) x =
      ∑ j, D.weight j t * (Z.upper (D.e j)).orbital.tests.eval ((D.q j).point t) (L (D.e j) x) := by
  filter_upwards [D.good, D.target] with t hw hq
  refine (hw.2 (fun e => (L e).toLinearMap) ht x).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hq j]
  rfl

/-- Bounded inversion with the same target rays for every test. -/
def inversion (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) :
    ArchOrbital.Ray.Inversion (A := KOrbital.invariant C) (B := fun e => (Z.upper e).orbital)
      U L v where
  Row := D.J
  datum := D.e
  target := D.q
  «over» := D.«over»
  weight := D.weight
  bound := D.bound
  formula := D.formula L ht

end CharacterRay

/-- A separating set of such rays supplies local injectivity by the jet argument. -/
def characterDirections (S : Set (KOrbital.invariant C).X) {A : Type}
    (rays : A → (KOrbital.invariant C).Ray) («over» : ∀ a, (rays a).Over S)
    (separates : Function.Injective (ArchOrbital.Ray.coordinates rays «over»))
    (data : ∀ a, Z.CharacterRay R U (rays a))
    (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) :
    ArchOrbital.Ray.Directions (A := KOrbital.invariant C) (B := fun e => (Z.upper e).orbital)
      S U L where
  D := A
  ray := rays
  «over» := «over»
  separates := separates
  inverse a := (data a).inversion L ht

end Langlands.Endoscopy.GeometricTransfer.KDiagram
