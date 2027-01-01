import Langlands.Endoscopy.Classification.OrderedCoefficients

/-! # Computing the coefficients of a measured ordered row -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum
open Langlands.GroupScheme SimultaneousTransfer LocalGroup
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe b g

private theorem cancel_ratio {a b x y : ℂˣ} {t : ℂ}
    (hx : t * (x : ℂ) = a) (hy : t * (y : ℂ) = b) : a * b⁻¹ = x * y⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← hx, ← hy]
  ac_rfl

private theorem reduce_source (s v d e : ℂ) (hd : d ≠ 0) :
    s * (v * (d / e)) / d = s / e * v := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = s * e⁻¹ * v * (d * d⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]

theorem orderedCoefficients : OrderedCoefficientsStatement.{b,g} := by
  intro F _ _ _ _ _ m
  have hr (x : m.N.Pairs m.E) : m.N.twistRoot * (m.A.Δ x : ℂ) = m.reduced x := m.normalized x
  refine ⟨fun x y => (cancel_ratio (hr x) (hr y)).trans (m.A.ratio x y), ?_, ?_⟩
  · intro a x
    exact mul_assoc a m.scalar (m.terms.prime x)
  intro L P N O c r C h k hs ht δ G U V inc π ν S A B hd
  constructor
  · intro i
    obtain ⟨_,_,hw,_⟩ := hs δ i
    let p := (C.source δ i).val
    have hm : p.val ∈ m.N.locus m.E δ.val := (m.reps δ).classes.mem (C.source δ i)
    have hw' : ((O.source (C.row δ)).term i).weight =
        (C.scale δ : ℂ) * Transfer.rawFactor m.A δ.val p := hw
    rw [Measured.coeff, hw', hd.1 i, Transfer.rawFactor, NormData.extend, dite_eq_left hm,
      hr, Transfer.deltaIV]
    simp only [fibre, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    exact reduce_source _ _ _ _ (m.X.D.discriminant_ne_zero p)
  · rintro ⟨j,l⟩
    obtain ⟨_,_,_,_,hw,_⟩ := ht δ (j,l)
    change ((O.pos (C.row δ)).term j).weight * ((O.neg (C.row δ)).term l).weight =
      (C.scale δ : ℂ) at hw
    change A.coeff j * B.coeff l = ((m.fibre C δ).scale : ℂ)
    simp only [Measured.coeff, div_mul_div_comm, hw, hd.2, fibre, Units.val_div_eq_div_val,
      Units.val_mk0]

end Langlands.Endoscopy.Classification.PacketTable.Orbital.Datum
