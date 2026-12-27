import Langlands.Endoscopy.EllipticSL2.TorusExtension

/-! # The rational Cayley chart at split and nonsplit places -/

noncomputable section
open scoped QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.Cayley
set_option autoImplicit false

section Field
variable {F K : Type} [Field F] [Field K] {d x : F}

/-- Coordinates in the quadratic basis. -/
def coords (z : Torus d) : F × F := (z.val.val.re, z.val.val.im)

theorem coords_injective (d : F) : Function.Injective (coords (d := d)) :=
  fun _ _ h => Subtype.ext (Units.ext (QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))

/-- Coordinate formula, to be used on `1 - d*x² ≠ 0`. -/
def formula (d x : F) : F × F :=
  ((1 + d * x ^ 2) / (1 - d * x ^ 2), 2 * x / (1 - d * x ^ 2))

theorem den_ne (d : F) [hd : Fact (¬ IsSquare d)] (x : F) : 1 - d * x ^ 2 ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by rintro rfl; simp at h
  apply hd.out
  refine ⟨x⁻¹, ?_⟩
  field_simp
  linear_combination -h

def unit (d x : F) (h : 1 - d * x ^ 2 ≠ 0) : (Extension d)ˣ :=
  have hu : IsUnit (⟨1,x⟩ : Extension d) := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
    simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h
  hu.unit

/-- Hilbert image of `1 + xη` over an arbitrary field, including the split case. -/
def point (d x : F) (h : 1 - d * x ^ 2 ≠ 0) : Torus d := hilbertMap d (unit d x h)

theorem coords_point (h : 1 - d * x ^ 2 ≠ 0) : coords (point d x h) = formula d x := by
  have he : (point d x h).val.val * star (⟨1,x⟩ : Extension d) = (⟨1,x⟩ : Extension d) := by
    exact congrArg Units.val (div_mul_cancel (unit d x h) (star (unit d x h)))
  have hm := congrArg (fun z => z * (⟨1,x⟩ : Extension d)) he
  change (point d x h).val.val * star (⟨1,x⟩ : Extension d) * ⟨1,x⟩ = _ at hm
  rw [mul_assoc, mul_comm (star _), ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hm
  apply Prod.ext
  · apply (eq_div_iff h).mpr
    simpa [coords, QuadraticAlgebra.norm_def, pow_two, mul_assoc] using
      congrArg QuadraticAlgebra.re hm
  · apply (eq_div_iff h).mpr
    simpa [coords, QuadraticAlgebra.norm_def, pow_two, mul_assoc, two_mul] using
      congrArg QuadraticAlgebra.im hm

theorem den_map (f : F →+* K) (h : 1 - d * x ^ 2 ≠ 0) : 1 - f d * f x ^ 2 ≠ 0 := by
  simpa using (map_ne_zero f).mpr h

theorem map_point (f : F →+* K) (h : 1 - d * x ^ 2 ≠ 0) :
    mapTorus f d (point d x h) = point (f d) (f x) (den_map f h) := by
  apply coords_injective
  change Prod.map f f (coords (point d x h)) = _
  rw [coords_point, coords_point]
  simp [formula, map_ofNat]

theorem im_point [CharZero F] (h : 1 - d * x ^ 2 ≠ 0) :
    (point d x h).val.val.im ≠ 0 ↔ x ≠ 0 := by
  change (coords (point d x h)).2 ≠ 0 ↔ _
  rw [coords_point]
  simp [formula, h]

/-- Inverse parameter at a regular point. -/
def param (z : Torus d) : F := z.val.val.im / (1 + z.val.val.re)

theorem inverse [CharZero F] (hd : d ≠ 0) (z : Torus d) (hz : z.val.val.im ≠ 0) :
    1 - d * param z ^ 2 ≠ 0 ∧ formula d (param z) = coords z := by
  have he : d * z.val.val.im ^ 2 = (z.val.val.re - 1) * (1 + z.val.val.re) := by
    have hn := norm_one z
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero] at hn
    linear_combination -hn
  have ha : 1 + z.val.val.re ≠ 0 := by
    intro h
    exact (mul_ne_zero hd (pow_ne_zero 2 hz)) (he.trans (by rw [h, mul_zero]))
  have hp : d * param z ^ 2 = (z.val.val.re - 1) / (1 + z.val.val.re) := by
    unfold param
    field_simp
    linear_combination he
  have he' : 1 - d * param z ^ 2 = 2 / (1 + z.val.val.re) := by
    rw [hp]
    field_simp
    ring
  constructor
  · rw [he']
    exact div_ne_zero two_ne_zero ha
  · unfold formula coords
    rw [he', hp]
    unfold param
    apply Prod.ext <;> dsimp <;> field_simp
    ring

theorem point_param [CharZero F] (hd : d ≠ 0) (z : Torus d) (hz : z.val.val.im ≠ 0) :
    point d (param z) (inverse hd z hz).1 = z :=
  coords_injective d ((coords_point _).trans (inverse hd z hz).2)

theorem continuousAt_formula [TopologicalSpace F] [IsTopologicalDivisionRing F]
    (h : 1 - d * x ^ 2 ≠ 0) : ContinuousAt (formula d) x := by
  unfold formula
  fun_prop (disch := exact h)

end Field

attribute [local instance high] torusTopology

theorem point_eq_cayley {F : Type} [NontriviallyNormedField F]
    (d : F) [Fact (¬ IsSquare d)] (x : F) : point d x (den_ne d x) = cayley d x :=
  coords_injective d (coords_point _)

theorem denseRange_cayley {F : Type} [NontriviallyNormedField F] [CharZero F]
    (d : F) [hd : Fact (¬ IsSquare d)] : DenseRange (cayley d) := by
  refine Dense.mono ?_ (dense_regular d)
  intro z hz
  refine ⟨param z, ?_⟩
  have hd' : d ≠ 0 := by rintro rfl; exact hd.out ⟨0, by simp⟩
  rw [← point_eq_cayley]
  exact point_param hd' z hz

end Langlands.Endoscopy.EllipticSL2.Cayley
