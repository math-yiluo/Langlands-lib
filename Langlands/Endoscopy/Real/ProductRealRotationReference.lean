import Langlands.Endoscopy.Real.ProductRealRotationShuffle

/-! # Detecting a reference by assignments of a single nontrivial splitting -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open EvenOrthogonal (Half)
open EllipticCorner SignBlock

variable {m : ℕ} {u : PairSigns m}

/-- Simultaneous evaluation of all relative labels of signature `u`. -/
def rotationEvaluation (u : PairSigns m) : RotationDual m →* (RotationSigns u → ℂˣ) where
  toFun x v := rotationLabel v x
  map_one' := funext fun v => map_one (rotationLabel v)
  map_mul' x y := funext fun v => map_mul (rotationLabel v) x y

theorem rotationEvaluation_apply (u z : PairSigns m) (v : RotationSigns u) :
    rotationEvaluation u (toRotationDual m z) v = signLabel m z (v.val / u) := by
  exact signLabel_comm (v.val / u) z

private theorem swap_div {i j : Half m} (h : u i ≠ u j) :
    (u ∘ Equiv.swap i j) / u = Pi.mulSingle i (-1) / Pi.mulSingle j (-1) := by
  have hij : i ≠ j := ne_of_apply_ne u h
  have hd : u j / u i = -1 := by
    rcases Int.units_eq_one_or (u j / u i) with e|e
    · exact (h (div_eq_one.mp e).symm).elim
    · exact e
  funext k
  rw [Pi.div_apply,Pi.div_apply,Function.comp_apply]
  by_cases hki : k = i
  · subst k
    rw [Equiv.swap_apply_left,Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hij,div_one,hd]
  by_cases hkj : k = j
  · subst k
    rw [Equiv.swap_apply_right,Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hij.symm,
      one_div,← hd,inv_div]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj,Pi.mulSingle_eq_of_ne hki,
    Pi.mulSingle_eq_of_ne hkj,div_self',div_self']

private theorem constant_of_evaluation {z : PairSigns m}
    (h : rotationEvaluation u (toRotationDual m z) = 1)
    {i j : Half m} (hij : u i ≠ u j) : z i = z j := by
  let v : RotationSigns u := ⟨u ∘ Equiv.swap i j,
    Fintype.card_congr ((Equiv.swap i j).subtypeEquiv
      (p := fun k => (u ∘ Equiv.swap i j) k = 1) (q := fun k => u k = 1) fun _ => Iff.rfl)⟩
  have hs : v.val / u = Pi.mulSingle i (-1) / Pi.mulSingle j (-1) := swap_div hij
  have he : rotationEvaluation u (toRotationDual m z) v = 1 := congrFun h v
  rw [rotationEvaluation_apply,hs,map_div,signLabel_single,signLabel_single,div_eq_one] at he
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  exact congrArg Units.val he

/-- Both sign blocks being nonempty, the relative labels separate the dual classes. -/
theorem rotationEvaluation_injective (hu : ∃ i j, u i ≠ u j) :
    Function.Injective (rotationEvaluation u) := by
  obtain ⟨i,j,hij⟩ := hu
  intro x y h
  have hd : rotationEvaluation u (x / y) = 1 := by rw [map_div,h,div_self']
  rw [← div_eq_one]
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range (x / y)
  change toRotationDual m z = x / y at hz
  rw [← hz] at hd ⊢
  have he : z = diagonalSigns m (z i) := by
    funext k
    change z k = z i
    by_cases hk : u k = u i
    · exact (constant_of_evaluation hd (hk ▸ hij : u k ≠ u j)).trans
        (constant_of_evaluation hd hij).symm
    exact constant_of_evaluation hd hk
  exact (QuotientGroup.eq_one_iff (N := (diagonalSigns m).range) z).mpr ⟨z i,he.symm⟩

theorem reference_trivial_iff (hu : ∃ i j, u i ≠ u j) (z : PairSigns m) :
    (∀ v : RotationSigns u, signLabel m (z / alternating m) (v.val / u) = 1) ↔
      z = alternating m ∨ z = -alternating m := by
  simp_rw [← rotationEvaluation_apply]
  rw [show (∀ v, rotationEvaluation u (toRotationDual m (z / alternating m)) v = 1) ↔
    rotationEvaluation u (toRotationDual m (z / alternating m)) = 1 from funext_iff.symm,
    map_div,map_div,div_eq_one,(rotationEvaluation_injective hu).eq_iff,toRotationDual_eq_iff]

variable {s : Shape} {hn : s.NO = 2 * (m + 1)} {z : PairSigns m} {d : ℝˣ}
  {e : Chart d z} {E : ComplexChart e} {l : Torus s} {δ : EvenOrthogonal.full m d} {b : Points m}

theorem SignBlock.denominatorRatio_ne (he : s.NO % 2 = 0) (w : Index s → ℤˣ)
    {t : Coordinates s} (ht : denominator t ≠ 0) : denominatorRatio w t ≠ 0 := by
  obtain ⟨hp,hn,_⟩ := block_denominators_ne he 1 w ht
  exact div_ne_zero (mul_ne_zero hp hn) ht

namespace IsRotationInvariant
variable (h : IsRotationInvariant hn E l δ b)

/-- Ordinary invariant times the ordered denominator ratio at the assigned signs. -/
def ordinaryFactor (v : PairSigns m) : ℂ :=
  (Ordinary.pairing m h.ordinaryClass v : ℂ) * denominatorRatio (chamberSigns hn v) (coords l)

theorem ordinaryFactor_ne (hl : denominator (coords l) ≠ 0) (v : PairSigns m) :
    h.ordinaryFactor v ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (denominatorRatio_ne (by omega) _ hl)

theorem assignmentFactor_reference (hl : denominator (coords l) ≠ 0) (v : RotationSigns u) :
    h.assignmentFactor u v.val = (signLabel m (z / alternating m) (v.val / u) : ℂ) *
      h.ordinaryFactor v.val := by
  rw [h.assignmentFactor_eq_ratio hl u v,ordinaryFactor,mul_left_comm]

theorem assignmentFactor_eq_ordinaryFactor (hl : denominator (coords l) ≠ 0)
    (hz : z = alternating m ∨ z = -alternating m) (v : RotationSigns u) :
    h.assignmentFactor u v.val = h.ordinaryFactor v.val := by
  have he : toRotationDual m (z / alternating m) = 1 := by
    rw [map_div,div_eq_one,toRotationDual_eq_iff]
    exact hz
  rw [h.assignmentFactor_reference hl v,← rotationEvaluation_apply,he,map_one,
    Pi.one_apply,Units.val_one,one_mul]

theorem assignmentFactor_eq_ordinaryFactor_iff (hl : denominator (coords l) ≠ 0)
    (hu : ∃ i j, u i ≠ u j) :
    (∀ v : RotationSigns u, h.assignmentFactor u v.val = h.ordinaryFactor v.val) ↔
      z = alternating m ∨ z = -alternating m := by
  refine ⟨fun ha => (reference_trivial_iff hu z).mp ?_,h.assignmentFactor_eq_ordinaryFactor hl⟩
  intro v
  apply Units.ext
  apply mul_right_cancel₀ (h.ordinaryFactor_ne hl v.val)
  rw [← h.assignmentFactor_reference hl v,ha,Units.val_one,one_mul]

theorem assignmentFactor_eq_ordinaryFactor_of_constant (hl : denominator (coords l) ≠ 0)
    (hu : ∀ i j, u i = u j) (v : RotationSigns u) :
    h.assignmentFactor u v.val = h.ordinaryFactor v.val := by
  obtain ⟨p,hp⟩ := exists_matching_permutations hn u
  have hv : v.val = u := by
    funext i
    obtain ⟨j,hj⟩ := (p v).surjective (chamberOrder hn i)
    have he := congrFun (hp v) j
    rw [Function.comp_apply,hj,chamberSigns,Function.comp_apply,Equiv.symm_apply_apply] at he
    exact he.trans (hu _ i)
  rw [h.assignmentFactor_reference hl v,hv,div_self',map_one,Units.val_one,one_mul]

end IsRotationInvariant
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
