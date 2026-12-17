import Langlands.Endoscopy.Real.RealEllipticSplittingStatement

/-! # Sign representatives for real cohomology of fixed points in an elliptic torus -/

namespace Langlands.Endoscopy.Real

namespace EllipticSplitting

universe u

variable {X : Type u} [CommGroup X] (θ : MulAut X)

/-- A sign character in the kernel takes only positive values. -/
theorem signClass_injective : Function.Injective ((classOf θ).comp (signCycle θ)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro s h
  obtain ⟨b, hb⟩ := (descend θ (signCycle θ s)).mp h
  refine Subtype.ext (MonoidHom.ext fun x => ?_)
  change s.val x = 1
  have hp : 0 < (delta b x : ℂ).re := by
    rw [delta_apply, Units.val_mul, Units.coe_star, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
    exact Complex.normSq_pos.mpr (b x).ne_zero
  rw [hb] at hp
  change 0 < ((s.val x : ℤ) : ℂ).re at hp
  rcases Int.units_eq_one_or (s.val x) with hx | hx
  · exact hx
  · norm_num [hx] at hp

/-- The positive square root of the norm is multiplicative on all complex units. -/
theorem magnitude_boundary (t : Point X) : ∃ b : Point X, delta b = magnitude.comp t := by
  let root : ℂˣ →* ℂˣ := {
    toFun z := Units.mk0 (Real.sqrt ‖(z : ℂ)‖ : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr z.ne_zero)).ne')
    map_one' := Units.ext (by simp)
    map_mul' z w := Units.ext (by simp [Real.sqrt_mul (norm_nonneg _)]) }
  refine ⟨root.comp t, MonoidHom.ext fun x => ?_⟩
  rw [delta_apply]
  apply Units.ext
  rw [Units.val_mul, Units.coe_star, Complex.star_def]
  change (Real.sqrt ‖(t x : ℂ)‖ : ℂ) * starRingEnd ℂ (Real.sqrt ‖(t x : ℂ)‖ : ℂ) =
    (‖(t x : ℂ)‖ : ℂ)
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _)]

/-- Dividing a real unit by its magnitude gives a square root of one. -/
private theorem normalized_sq (z : ℂˣ) (hz : z = star z) :
    ((z / magnitude z : ℂˣ) : ℂ) ^ 2 = 1 := by
  have hm : star (magnitude z) = magnitude z := by
    apply Units.ext
    rw [Units.coe_star]
    exact Complex.conj_ofReal _
  have he := magnitude_mul z
  rw [hm, ← hz] at he
  rw [sq, ← Units.val_mul, div_mul_div_comm, he, div_self', Units.val_one]

/-- Normalizing a cocycle by its magnitude yields an invariant sign character. -/
theorem exists_signCycle (t : cycles θ) :
    ∃ s : signs θ, (signCycle θ s).val = t.val / magnitude.comp t.val := by
  let q := t.val / magnitude.comp t.val
  let ι := Units.map (Int.castRingHom ℂ).toMonoidHom
  have hi : Function.Injective ι := by
    intro a b h
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    exact congrArg Units.val h
  have hq (x : X) : ∃ a : ℤˣ, ι a = q x := by
    have hx := DFunLike.congr_fun ((mem_cycles θ t.val).mp t.property).2 x
    rw [MonoidHom.mul_apply, sigma_apply, MonoidHom.one_apply, mul_inv_eq_one] at hx
    have hs : (q x : ℂ) ^ 2 = 1 := normalized_sq (t.val x) hx
    rcases sq_eq_one_iff.mp hs with he | he
    · exact ⟨1, (map_one ι).trans (Units.ext he.symm)⟩
    · refine ⟨-1, Units.ext ?_⟩
      change ((↑(-1 : ℤˣ) : ℤ) : ℂ) = _
      simp [he]
  choose s hs using hq
  let χ : X →* ℤˣ := {
    toFun := s
    map_one' := hi (by rw [hs, map_one, map_one])
    map_mul' x y := hi (by rw [hs, map_mul, map_mul, hs, hs]) }
  have hχ : χ ∈ signs θ := by
    intro x
    apply hi
    change ι (s (θ x)) = ι (s x)
    rw [hs, hs]
    change t.val (θ x) / magnitude (t.val (θ x)) = t.val x / magnitude (t.val x)
    rw [t.property.1 x]
  exact ⟨⟨χ, hχ⟩, MonoidHom.ext hs⟩

/-- A cocycle and its sign character differ by the boundary of a square root. -/
theorem signClass_surjective : Function.Surjective ((classOf θ).comp (signCycle θ)) := by
  intro c
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (boundary θ).range c
  obtain ⟨s, hs⟩ := exists_signCycle θ t
  obtain ⟨b, hb⟩ := magnitude_boundary t.val
  refine ⟨s, ((class_eq θ t (signCycle θ s)).mpr ⟨b, ?_⟩).symm⟩
  rw [hs]
  exact hb.trans (div_div_cancel t.val (magnitude.comp t.val)).symm

end EllipticSplitting

open EllipticSplitting

/-- Invariant signs classify real cohomology of the full fixed subgroup. -/
theorem realEllipticSplitting : RealEllipticSplittingStatement :=
  fun _ _ θ => ⟨signClass_injective θ, signClass_surjective θ⟩

end Langlands.Endoscopy.Real
