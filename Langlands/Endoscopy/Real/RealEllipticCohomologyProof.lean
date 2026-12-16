import Langlands.Endoscopy.Real.RealEllipticCohomologyStatement
import Langlands.Endoscopy.Real.RealEllipticFourierStatement

/-! # Sign and circle coordinates for real twisted cohomology -/

namespace Langlands.Endoscopy.Real

namespace EllipticCohomology

open EvenOrthogonal

variable {m : ℕ}

/-- The only padded sign and circle representative in the boundary subgroup is the identity. -/
theorem comparison_injective (m : ℕ) : Function.Injective (comparison m) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨s, t⟩ h
  obtain ⟨g, hg⟩ := (classOf_eq_one (representative m (s, pad m t))).mp h
  refine Prod.ext ?_ ?_
  · funext i
    change s i = 1
    have hp := boundary_pos g i
    rw [hg] at hp
    change 0 < ((s i : ℤ) : ℂ).re at hp
    rcases Int.units_eq_one_or (s i) with hi | hi
    · exact hi
    · norm_num [hi] at hp
  · funext i
    have ht := boundary_fixed g i
    rw [hg] at ht
    exact Circle.ext (congrArg Units.val ht)

/-- On a coordinate fixed by the diagram involution the point has norm one. -/
private theorem fixed_norm (p : cycles m) (i : Fin m) :
    ‖(p.val.2 (some i) : ℂ)‖ = 1 := by
  have h := congrFun p.property.2 (some i)
  change p.val.1 (some i) * p.val.2 (some i) =
    p.val.1 (some i) * (star (p.val.2 (some i)))⁻¹ at h
  have e := congrArg Units.val (eq_inv_iff_mul_eq_one.mp (mul_left_cancel h))
  rw [Units.val_mul, Units.coe_star, Complex.star_def, Complex.mul_conj, Units.val_one,
    Complex.ofReal_eq_one] at e
  rw [Complex.norm_def, e, Real.sqrt_one]

/-- Divide by a boundary so the last point coordinate is one and the cocycle is a sign tuple. -/
private theorem normalize (p : cycles m) : ∃ q : cycles m,
    classOf m q = classOf m p ∧ q.val.2 none = 1 ∧ q.val.1⁻¹ = q.val.1 := by
  choose a ha using fun i : Fin m => CompactBinary.complex_square (p.val.1 (some i))
  obtain ⟨b, hb⟩ := CompactBinary.complex_square (p.val.2 none)
  let g : Points m := fun i => Option.elim i b a
  let q := p / boundary m g
  have hl : q.val.2 none = 1 := by
    change p.val.2 none / (b / b⁻¹) = 1
    rw [div_inv_eq_mul, hb, div_self']
  refine ⟨q, ?_, hl, ?_⟩
  · exact ((classOf_eq p q).mpr ⟨g, (div_div_cancel p (boundary m g)).symm⟩).symm
  · funext i
    cases i with
    | none =>
      have h := congrFun q.property.2 none
      change (q.val.1 none)⁻¹ * q.val.2 none = q.val.1 none * (star (q.val.2 none))⁻¹ at h
      rw [hl, star_one, inv_one, mul_one, mul_one] at h
      exact h
    | some i =>
      have hz := congrFun p.property.1 (some i)
      change p.val.1 (some i) * (star (p.val.1 (some i)))⁻¹ = 1 at hz
      rw [mul_inv_eq_one] at hz
      change (p.val.1 (some i) / (a i / (star (a i))⁻¹))⁻¹ =
        p.val.1 (some i) / (a i / (star (a i))⁻¹)
      rw [div_inv_eq_mul, inv_eq_iff_mul_eq_one, div_mul_div_comm, div_eq_one,
        mul_mul_mul_comm (a i), ← star_mul, ha, ← hz]

/-- Every class has a representative with its last point coordinate padded by one. -/
theorem comparison_surjective (m : ℕ) : Function.Surjective (comparison m) := by
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (boundary m).range x
  obtain ⟨q, he, hl, hq⟩ := normalize p
  obtain ⟨s, hs, _⟩ := (ellipticSigns_range _).mp hq
  let t : Fin m → Circle := fun i =>
    ⟨(q.val.2 (some i) : ℂ), mem_sphere_zero_iff_norm.mpr (fixed_norm q i)⟩
  refine ⟨(s, t), Eq.trans ?_ he⟩
  change classOf m (representative m (s, pad m t)) = classOf m q
  apply congrArg (classOf m)
  refine Subtype.ext (Prod.ext hs ?_)
  funext i
  cases i with
  | none => exact (map_one Circle.toUnits).trans hl.symm
  | some i => exact Units.ext rfl

end EllipticCohomology

open EllipticCohomology

/-- The signs and the circle coordinates on the fixed factors classify the twisted classes. -/
theorem realEllipticCohomology : RealEllipticCohomologyStatement :=
  fun m => ⟨comparison_injective m, comparison_surjective m⟩

end Langlands.Endoscopy.Real
