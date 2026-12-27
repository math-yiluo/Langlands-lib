import Langlands.Endoscopy.Real.ProductRealRotationTransfer
import Langlands.Endoscopy.Real.RealEllipticCornerStatement

/-! # Cancellation of the alternating reference against the chamber shuffle -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open EvenOrthogonal (Half)
open EllipticCorner SignBlock

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1))

theorem chamberOrder_lt_iff (i j : Half m) :
    chamberOrder hn i < chamberOrder hn j ↔ position j < position i := by
  change torusRho m i < torusRho m j ↔ _
  cases i <;> cases j <;> simp only [torusRho, stableWeight, position, Option.elim] <;> omega

theorem alternating_chamber (j : Index s) :
    (ellipticSigns m (alternating m) ((chamberOrder hn).symm j) : ℂ) =
      ∏ i, if j < i then (-1 : ℂ) else 1 := by
  obtain ⟨a,rfl⟩ := (chamberOrder hn).surjective j
  rw [Equiv.symm_apply_apply, ← Equiv.prod_comp (chamberOrder hn)]
  change ((((-1 : ℤˣ) ^ position a : ℤˣ) : ℤ) : ℂ) = _
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, chamberOrder_lt_iff hn]
  rw [← Finset.prod_filter, Finset.prod_const]
  have he : (Finset.univ.filter fun i : Half m => position i < position a) =
      ((Finset.univ.erase a).filter fun i => position i < position a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => ⟨ne_of_apply_ne position h.ne,h⟩,And.right⟩
  rw [he,earlier]

private theorem internal_pairs (ι : Type*) [Fintype ι] [LinearOrder ι] :
    (∏ j : ι, ∏ i : ι, if j < i then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (Fintype.card ι).choose 2 := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  rw [Finset.prod_comm, ← Equiv.prod_comp e.toEquiv]
  have h (i : Fin (Fintype.card ι)) :
      (∏ j : ι, if j < e i then (-1 : ℂ) else 1) = (-1 : ℂ) ^ i.val := by
    rw [← Equiv.prod_comp e.toEquiv]
    simp only [OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
    rw [← Finset.prod_filter, Finset.prod_const,
      show (Finset.univ.filter fun j => j < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  simp only [OrderIso.coe_toEquiv, h, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

theorem signLabel_chamber (z u : PairSigns m) :
    (signLabel m z u : ℂ) = ∏ j : Neg (chamberSigns hn u),
      (ellipticSigns m z ((chamberOrder hn).symm j) : ℂ) := by
  rw [signLabel_comm]
  change ((∏ i, if u i = 1 then 1 else ellipticSigns m z i : ℂˣ) : ℂ) = _
  rw [Units.coe_prod, ← Equiv.prod_comp (chamberOrder hn).symm,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i => chamberSigns hn u i = 1)]
  have hp (i : Pos (chamberSigns hn u)) : u ((chamberOrder hn).symm i) = 1 := i.property
  have hq (j : Neg (chamberSigns hn u)) : u ((chamberOrder hn).symm j) ≠ 1 := j.property
  simp only [hp,hq,ite_true,ite_false,Units.val_one,Finset.prod_const_one,one_mul]

theorem signLabel_alternating (u : PairSigns m) :
    (signLabel m (alternating m) u : ℂ) = shuffle (chamberSigns hn u) *
      (-1 : ℂ) ^ (Fintype.card (Neg (chamberSigns hn u))).choose 2 := by
  rw [signLabel_chamber hn, ← internal_pairs, shuffle, Finset.prod_comm (s := Finset.univ
    (α := Pos (chamberSigns hn u))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [alternating_chamber hn, ← Fintype.prod_subtype_mul_prod_subtype
    (fun i => chamberSigns hn u i = 1)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
  have he : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
  rcases lt_or_gt_of_ne he with h|h <;> simp [h,not_lt.mpr h.le]

theorem alternating_shuffle (u : PairSigns m) (v : RotationSigns u) :
    (((signLabel m (alternating m) v.val / signLabel m (alternating m) u : ℂˣ) : ℂ) *
      shuffle (chamberSigns hn u)) = shuffle (chamberSigns hn v.val) := by
  obtain ⟨p,hp⟩ := exists_matching_permutations hn u
  have hc : Fintype.card (Neg (chamberSigns hn u)) =
      Fintype.card (Neg (chamberSigns hn v.val)) := by
    rw [← hp v]
    exact Fintype.card_congr ((p v).subtypeEquiv fun _ => Iff.rfl)
  rw [Units.val_div_eq_div_val, div_mul_eq_mul_div, div_eq_iff (Units.ne_zero _),
    signLabel_alternating hn, signLabel_alternating hn, hc]
  ring

theorem reference_shuffle (z u : PairSigns m) (v : RotationSigns u) :
    (((signLabel m z v.val / signLabel m z u : ℂˣ) : ℂ) * shuffle (chamberSigns hn u)) =
      (signLabel m (z / alternating m) (v.val / u) : ℂ) * shuffle (chamberSigns hn v.val) := by
  rw [← alternating_shuffle hn u v, ← mul_assoc, ← Units.val_mul, map_div (signLabel m),
    MonoidHom.div_apply, map_div, map_div, div_mul_cancel]

/-- Product of the two block denominators divided by the ambient denominator.
Each block inherits its order from the coordinates. -/
def SignBlock.denominatorRatio (u : Index s → ℤˣ) (t : Coordinates s) : ℂ :=
  (delta (fun i : Pos u => t i) * delta (fun i : Neg u => t i)) / denominator t

theorem SignBlock.denominatorRatio_eq (he : s.NO % 2 = 0) (u : Index s → ℤˣ)
    {t : Coordinates s} (ht : denominator t ≠ 0) :
    denominatorRatio u t = shuffle u * (cross u t)⁻¹ := by
  have h : cross u t ≠ 0 := (block_denominators_ne he 1 u ht).2.2
  rw [denominatorRatio, div_eq_iff ht, ← delta_eq_denominator he, delta_blocks u]
  rw [mul_left_comm, mul_mul_mul_comm (shuffle u), shuffle_sq, inv_mul_cancel₀ h, one_mul, mul_one]

variable {hn} {z : PairSigns m} {d : ℝˣ} {e : Chart d z} {E : ComplexChart e}
  {l : Torus s} {δ : EvenOrthogonal.full m d} {b : Points m}

theorem IsRotationInvariant.assignmentFactor_eq_ratio (h : IsRotationInvariant hn E l δ b)
    (hl : denominator (coords l) ≠ 0) (u : PairSigns m) (v : RotationSigns u) :
    h.assignmentFactor u v.val = (Ordinary.pairing m h.ordinaryClass v.val : ℂ) *
      ((signLabel m (z / alternating m) (v.val / u) : ℂ) *
        denominatorRatio (chamberSigns hn v.val) (coords l)) := by
  have he : s.NO % 2 = 0 := by omega
  have hc : cross (chamberSigns hn v.val) (coords l) ≠ 0 :=
    (block_denominators_ne he 1 _ hl).2.2
  have hd : mixedDisc (chamberSigns hn v.val) (coords l) =
      mixedDenominator (chamberSigns hn v.val) (coords l) *
      star (mixedDenominator (chamberSigns hn v.val) (coords l)) :=
    mixedDisc_circle _ l
  rw [assignmentFactor,reference_shuffle hn z u v,hd,mixedFactor_eq_inv_cross _ _ hc,
    denominatorRatio_eq he _ hl,mul_assoc]

theorem IsRotationInvariant.assignmentFactor_alternating (h : IsRotationInvariant hn E l δ b)
    (hl : denominator (coords l) ≠ 0) (hz : z = alternating m)
    (u : PairSigns m) (v : RotationSigns u) :
    h.assignmentFactor u v.val = (Ordinary.pairing m h.ordinaryClass v.val : ℂ) *
      denominatorRatio (chamberSigns hn v.val) (coords l) := by
  rw [h.assignmentFactor_eq_ratio hl u v, div_eq_one.mpr hz, map_one, MonoidHom.one_apply,
    Units.val_one, one_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
