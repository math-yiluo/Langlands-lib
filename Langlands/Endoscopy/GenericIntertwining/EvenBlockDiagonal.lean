import Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.EvenIntervalScalarProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCGeneration
import Langlands.Endoscopy.Classical.TitsEvenWingProof

/-! # The split cocharacters of the even orthogonal block scalars -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration

open ClassicalTits CentralBlocks GLBlocks BC.Intervals Even Even.Chart Even.Geometry
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points mid mid' rev_mid wingBasis isMiddleBlock_wingBasis
  swapMatrix wing_ne_zero)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints Classical
open private EvenBlocks.block_raw from Langlands.Endoscopy.GenericIntertwining.EvenIntervalScalarProof

universe u v
attribute [local instance] SplitBC.padic_charZero
variable {m n : ℕ} {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}

/-- The cocharacter of an interval in the unsigned coordinates. -/
def evenAxis (c : Cuts n) (k : c.ends) : Lattice n := ∑ j, axis (slot c k j)

omit [CharZero K] in
theorem evenAxis_mem (s : StandardFlag m d) (r : K) {c : Cuts (m + 1)}
    (hc : chartCuts s = c) (k : c.ends) :
    (turn s r).act (evenAxis c k) ∈ (level s r).splitCenter := by
  subst c
  have hi := first_mem (chartCuts s) k
  have hb := block_mem (level s r) (first (chartCuts s) k)
  have he := ((evenBlockGeometry s r).2.2 k _ hi.1 hi.2).2
  rw [evenAxis, map_sum]
  simp_rw [EvenBlocks.turn_axis]
  rcases he with he | he
  · exact he ▸ hb
  · rw [he] at hb
    exact neg_mem_iff.mp hb

theorem even_interval (c : Cuts n) (k : c.ends) (π : F.Carrierˣ) :
    glPart c (Pi.mulSingle k (GeneralLinear.scalar π) : c.Blocks F.Carrier) =
      diag F.Carrier (evenAxis c k) π := by
  have h := read_splitBC F .sp c k π
  simp only [splitBCAxis, block_eq_sum .sp (slot_inside c k _)] at h
  apply Units.ext
  rw [diag_val]
  exact h

private theorem middle_value (x : ClassicalTits.Lattice (m + 1)) (hx : x (Fin.last m) = 0)
    (i : Geometry.I (m + 1)) (hi : i.val = m ∨ i.val = m + 1) : exponent .even x i = 0 := by
  rcases hi with h | h
  · rw [show i = left .even (Fin.last m) from Fin.ext h, exponent_left, hx]
  · rw [show i = mid' m from Fin.ext h, ← rev_mid]
    change exponent .even x (left .even (Fin.last m)).rev = _
    rw [exponent_rev_left _ (by decide), hx, neg_zero]

theorem evenAxis_comm (c : Cuts m) (k : c.widen.ends) (t : Kˣ) (r : K) (hr : r ≠ 0) :
    Commute (diag K (evenAxis c.widen k) t) (wingBasis m r hr) := by
  have hx : evenAxis c.widen k (Fin.last m) = 0 := by
    rw [evenAxis, ← block_eq_sum .sp (first_mem c.widen k), block_apply .sp (first_mem c.widen k)]
    apply ite_eq_right
    intro h
    have hl := h.lt_last
    rw [Cuts.last_widen, Fin.val_last] at hl
    exact (not_lt_of_ge (SplitBC.last_le c)) hl
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diag_val, torus]
  ext i j
  erw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change t.val ^ exponent .even (evenAxis c.widen k) i * _ =
    _ * t.val ^ exponent .even (evenAxis c.widen k) j
  by_cases h : (wingBasis m r hr).val i j = 0
  · rw [h, zero_mul, mul_zero]
  rcases isMiddleBlock_wingBasis r hr i j h with he | ⟨hi,hj⟩
  · rw [show i = j from Fin.ext he, mul_comm]
  · rw [middle_value _ hx i hi, middle_value _ hx j hj, mul_comm]

theorem read_even_block (hr : r ^ 2 = algebraMap F.Carrier K d.val) (c : Cuts m)
    {e} (he : Tempered.IsEvenBlockChart F (⟨c, none⟩ : StandardFlag m d) e)
    (k : c.widen.ends) (π : F.Carrierˣ) :
    (frame m d r hr).read (e (Pi.mulSingle k (GeneralLinear.scalar π), 1)).val =
      torus .even K (evenAxis c.widen k) (unitMap K π) := by
  let x : c.Blocks F.Carrier := Pi.mulSingle k (GeneralLinear.scalar π)
  have h := he x 1
  rw [map_one] at h
  have h' := EvenBlocks.block_raw F d c x _ h
  change (readGL hr (e (x, 1)).val.val).val = _
  have hc := evenAxis_comm c k (unitMap K π) r (root_ne_zero hr)
  rw [readGL, h', show glPart c.widen x = _ from even_interval F c.widen k π, bc_diag,
    mul_assoc, show diag K (evenAxis c.widen k) (unitMap K π) * splitting m d r hr =
      splitting m d r hr * diag K (evenAxis c.widen k) (unitMap K π) from hc,
    inv_mul_cancel_left, diag_val]

theorem read_even_wing (hr : r ^ 2 = algebraMap F.Carrier K d.val) (c : Cuts m)
    (w : {w : F.Carrier // w ^ 2 = d.val}) {e} (he : Tempered.IsEvenWingChart F c w e)
    (k : c.finish.ends) (π : F.Carrierˣ) :
    (frame m d r hr).read (e (Pi.mulSingle k (GeneralLinear.scalar π))).val =
      torus .even K ((turn (⟨c, some w⟩ : StandardFlag m d) r).act (evenAxis c.finish k))
        (unitMap K π) := by
  let x : c.finish.Blocks F.Carrier := Pi.mulSingle k (GeneralLinear.scalar π)
  have h := congrArg (bc K) (wing_chart F he x)
  rw [map_mul, map_mul, show glPart c.finish x = _ from even_interval F c.finish k π, bc_diag,
    W, bc_wing] at h
  change (readGL hr (e x).val.val).val = _
  rw [← diag_val]
  congr 1
  have ew : (algebraMap F.Carrier K w.val) ^ 2 = r ^ 2 := by rw [← map_pow, w.property, hr]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ew with hw | hw
  · rw [RootChange.turn_of_eq (root_ne_zero hr) hw, Signed.act_identity]
    have hb : wingBasis m (algebraMap F.Carrier K w.val)
        ((map_ne_zero_iff _ (algebraMap F.Carrier K).injective).mpr (wing_ne_zero w)) =
        splitting m d r hr := by unfold splitting; congr 1
    rw [hb] at h
    rw [readGL, mul_assoc, h, inv_mul_cancel_left]
  · rw [RootChange.turn_of_eq_neg hw]
    have hb : wingBasis m (algebraMap F.Carrier K w.val)
        ((map_ne_zero_iff _ (algebraMap F.Carrier K).injective).mpr (wing_ne_zero w)) =
        splitting m d r hr * swapMatrix m := by
      unfold splitting
      rw [← wing_neg]
      congr 1
    rw [hb, ← mul_assoc, mul_assoc (splitting m d r hr), swap_diag, ← mul_assoc,
      mul_left_inj] at h
    rw [readGL, mul_assoc, h, inv_mul_cancel_left]

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration
