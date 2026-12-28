import Langlands.Endoscopy.Real.ProductRealRotationJointComparison

/-! # Change of the reference chart in the comparison of rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock

variable {s : Shape} {m : ℕ} {z z' r : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {a : Move s} {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {E : ComplexChart e} {j : Chart d z'} {J : ComplexChart j}
  {δ : EvenOrthogonal.full m d} {b b' : Points m}

theorem chart_signature (e : Chart d z) (j : Chart d z') : positivePlanes z' = positivePlanes z := by
  have he := ((realEllipticSignature m d).1 z).mp ⟨e⟩
  have hj := ((realEllipticSignature m d).1 z').mp ⟨j⟩
  omega

/-- Retain the assigned plane signs and compute relative labels with a new origin. -/
def RotationSigns.changeBase (hz : positivePlanes z' = positivePlanes z) :
    RotationSigns z ≃ RotationSigns z' where
  toFun v := ⟨v.val,v.property.trans hz.symm⟩
  invFun v := ⟨v.val,v.property.trans hz⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rotationLabel_changeBase (hz : positivePlanes z' = positivePlanes z)
    (v : RotationSigns z) (u : PairSigns m) :
    rotationLabel (RotationSigns.changeBase hz v) (toRotationDual m u) =
      signLabel m (z / z') u * rotationLabel v (toRotationDual m u) := by
  rw [rotationLabel_apply,rotationLabel_apply,mul_comm,← MonoidHom.mul_apply,← map_mul,
    div_mul_div_cancel]
  rfl

theorem RotationMark.rebase_iff (h : E.Stable J) :
    RotationMark hn E l δ r ↔ RotationMark hn J l δ r := by
  have hs {f : Chart d r} (F : ComplexChart f) : E.Stable F ↔ J.Stable F := by
    rw [realEllipticStable.stable_iff,realEllipticStable.stable_iff,← E.transition_mul J F,
      map_mul,(realEllipticStable.stable_iff E J).mp h,mul_one]
  exact exists_congr fun _ => exists_congr fun F => and_congr_left' (hs F)

namespace IsRotationInvariant

variable (hb : IsRotationInvariant hn E l δ b) (hJ : E.Stable J) (hl : StrongRotation (coords l))

include hb hJ hl in
/-- At a strong rotation the same target admits the cocycle multiplied by the
relative sign of the two source charts. -/
theorem rebase : IsRotationInvariant hn J l δ (b * ellipticSigns m (z / z')) := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  obtain ⟨t,ht⟩ := (hr.invariant_iff hl).mp hb
  apply (((RotationMark.rebase_iff hJ).mp hr).invariant_iff hl).mpr
  refine ⟨t,?_⟩
  rw [ht,mul_right_comm,← map_mul,div_mul_div_cancel]

include hb hJ hl in
theorem pairing_rebase (hb' : IsRotationInvariant hn J l δ b') (v : PairSigns m) :
    Ordinary.pairing m hb'.ordinaryClass v =
      signLabel m (z / z') v * Ordinary.pairing m hb.ordinaryClass v := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  rw [hb'.pairing_eq hl ((RotationMark.rebase_iff hJ).mp hr),hb.pairing_eq hl hr]
  exact rotationLabel_changeBase (chart_signature e j) ⟨r,hr.signature⟩ v

include hb hJ hl in
/-- The ratio is evaluated on the weight signs, independently of the assignment. -/
theorem assignmentFactor_rebase (hb' : IsRotationInvariant hn J l δ b') (u v : PairSigns m) :
    hb'.assignmentFactor u v = (signLabel m (z / z') u : ℂ) * hb.assignmentFactor u v := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  rw [hb'.assignmentFactor_eq hl ((RotationMark.rebase_iff hJ).mp hr),hb.assignmentFactor_eq hl hr]
  have hs : signLabel m (z / z') u * (signLabel m r v / signLabel m z u) =
      signLabel m r v / signLabel m z' u := by
    rw [map_div (signLabel m),MonoidHom.div_apply,mul_comm,div_mul_div_cancel]
  unfold blockScalar
  rw [← mul_div_assoc,← mul_assoc,← Units.val_mul,hs]

variable {u : PairSigns m}
  (L : TraceModel C a (Subtype.val : Pos (chamberSigns hn u) → Index s))
  (K : TraceModel C a (Subtype.val : Neg (chamberSigns hn u) → Index s))

include hb hJ hl in
theorem jointSum_rebase (hb' : IsRotationInvariant hn J l δ b') :
    hb'.jointSum L K = (signLabel m (z / z') u : ℂ) * hb.jointSum L K := by
  rw [jointSum,jointSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [hb.assignmentFactor_rebase hJ hl hb',mul_assoc]

end IsRotationInvariant
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
