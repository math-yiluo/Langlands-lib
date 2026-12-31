import Langlands.Endoscopy.Real.ProductRealRotationTraceMeasurable
import Langlands.Endoscopy.Real.ProductRealDenominator

/-! # A common denominator for the twisted elliptic rows -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EvenOrthogonal EllipticPlanes EllipticCohomology EllipticSliced
open EllipticDenominator (product product_pull_ne_zero)
open EllipticConnected (halfDim)

variable {m : ℕ} {k : Fin m → ℕ} {u : CompactElliptic m}

private theorem increasing_prod (f : Fin m → Fin m → ℂ) :
    (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, f p.val.1 p.val.2) =
      ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [← Finset.prod_subtype (p := fun ij : Fin m × Fin m => ij.1 < ij.2)
      (Finset.univ.filter fun ij => ij.1 < ij.2) (by simp) (fun ij => f ij.1 ij.2),
    Finset.prod_filter,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext; simp, Finset.prod_filter]

/-- The twisted denominator after multiplication by the character of the half sum. -/
def twistedDenominator (u : CompactElliptic m) : ℂ :=
  let a (i : Fin m) := Circle.toUnits (u (some i))
  (∏ i, ∏ j ∈ Finset.Ioi i, (traceCoord (a i) - traceCoord (a j))) * ∏ i, skew (a i)

theorem twistedDenominator_eq (u : CompactElliptic m) :
    twistedDenominator u = (ellipticCharacter (torusRho m) u).val * product (includeCircle m u) := by
  let a (i : Fin m) := includeCircle m u (some i)
  have he : (ellipticCharacter (torusRho m) u).val = ∏ i, (a i).val ^ (m - i.val) := by
    change (∏ i, Circle.toUnits (u i) ^ torusRho m i : ℂˣ).val = _
    rw [Fintype.prod_option,show torusRho m none = 0 from rfl,pow_zero,one_mul,Units.coe_prod]
    simp only [Units.val_pow_eq_pow_val]
    rfl
  rw [he,product,increasing_prod (fun i j => (1 - (a j / a i).val) *
    (1 - ((a i * a j)⁻¹).val)),← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  unfold twistedDenominator
  dsimp only
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = (a i).val ^ (m - i.val) *
    ((∏ j ∈ Finset.Ioi i, (1 - (a j / a i).val) * (1 - ((a i * a j)⁻¹).val)) *
      (1 - ((a i)⁻¹).val ^ 2))
  rw [show m - i.val = (Finset.Ioi i).card + 1 by rw [Fin.card_Ioi]; omega,
    pow_succ,mul_mul_mul_comm, long,← Finset.prod_const,← Finset.prod_mul_distrib]
  simp only [div_eq_inv_mul,pair]
  rfl

/-- Sign of the signed order acting on the ordinary coordinates. -/
def twistedOrientation (w : SignedOrder m) : ℂ :=
  (w.1.sign : ℤ) * ∏ i, if w.2 i then (-1 : ℂ) else 1

theorem twistedOrientation_ne (w : SignedOrder m) : twistedOrientation w ≠ 0 := by
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr ?_)
  · exact_mod_cast w.1.sign.ne_zero
  · intro i _; split <;> simp

theorem twistedDenominator_pull (w : SignedOrder m) (u : CompactElliptic m) :
    twistedDenominator (w.pullCircle u) = twistedOrientation w * twistedDenominator u := by
  let a (i : Fin m) := Circle.toUnits (u (some i))
  have hp (i : Fin m) : Circle.toUnits (w.pullCircle u (some i)) =
      if w.2 i then (a (w.1 i))⁻¹ else a (w.1 i) := by
    change Circle.toUnits (if w.2 i then (u (some (w.1 i)))⁻¹ else u (some (w.1 i))) = _
    split
    · exact map_inv Circle.toUnits _
    · rfl
  have ht (i : Fin m) : traceCoord (Circle.toUnits (w.pullCircle u (some i))) =
      traceCoord (a (w.1 i)) := by
    rw [hp]; split <;> simp [traceCoord,add_comm]
  have hs (i : Fin m) : skew (Circle.toUnits (w.pullCircle u (some i))) =
      (if w.2 i then (-1 : ℂ) else 1) * skew (a (w.1 i)) := by
    rw [hp]; split <;> simp [skew]
  have hv := w.1.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j => traceCoord (a i) - traceCoord (a j)) (by intros; simp)
  simp only [twistedDenominator,ht,hs,Finset.prod_mul_distrib,hv,
    Equiv.prod_comp w.1 (fun i => skew (a i)),twistedOrientation]
  exact mul_mul_mul_comm _ _ _ _

/-- The finite character sum for one prescribed assignment of the plane signs. -/
def twistedNumerator (t : PairSigns m) (k : Fin m → ℕ) (u : CompactElliptic m) (y : PairSigns m) : ℂ :=
  ∑ w : SignedOrder m, if w.pullSigns t = y then
    (twistedOrientation w)⁻¹ * (ellipticCharacter (stableWeight k) (w.pullCircle u)).val else 0

theorem characterTerm_mul_twistedDenominator (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (hu : u ∈ simpleCoordinates m) (w : SignedOrder m) :
    characterTerm (stableWeight k - torusRho m) w u * twistedDenominator u =
      (twistedOrientation w)⁻¹ * (ellipticCharacter (stableWeight k) (w.pullCircle u)).val := by
  have he := twistedDenominator_pull w u
  rw [twistedDenominator_eq] at he
  rw [← ellipticCharacter_restore ha hp,Units.val_mul,← (inv_mul_eq_iff_eq_mul₀
    (twistedOrientation_ne w)).mpr he]
  unfold characterTerm tuple
  have h := product_pull_ne_zero u hu w
  field_simp

theorem twistedEntry_mul_twistedDenominator (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (hu : u ∈ simpleCoordinates m) (t y : PairSigns m) :
    twistedEntry t (stableWeight k - torusRho m) u y * twistedDenominator u =
      (-1 : ℂ) ^ halfDim m * twistedNumerator t k u y := by
  rw [twistedEntry,mul_assoc,Finset.sum_mul,twistedNumerator]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · exact characterTerm_mul_twistedDenominator ha hp hu w
  · exact zero_mul _

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
