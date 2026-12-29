import Langlands.Endoscopy.GeometricTransfer.KEllipticTorus
import Langlands.Endoscopy.GeometricTransfer.KSectionCoordinates

/-! # Torus coordinates of a comparison of two normalizing Weil sections -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer Parameter Data
variable {M N : Type} [CommGroup M] [CommGroup N]
  {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {E : EndoscopicDatum L a} {C : Characters M}

/-- A source section independent of the choice of endoscopic datum. -/
structure ReferenceSection (L : TwistedMatrixLGroup RealWeil) (C : Characters M)
    (u : ComplexDual M →* ComplexGL L.n) (θ : M →* M) where
  n : RealWeil →* ComplexGL L.n
  continuous : Continuous n
  mem : ∀ w, (n w, w) ∈ L.group
  action : ∀ w x, n w * u x = u (C.dualAction w x) * n w
  commute : ∀ w, L.twist * n w = n w * L.twist
  twist : ∀ x, L.twist * u x = u (dualMap θ x) * L.twist

namespace NormalizingSection
variable (U : NormalizingSection E C) (R : ReferenceSection L C U.torus U.θ)
  (H : U.TorusChart)

private theorem first_range (H : U.TorusChart) (w : RealWeil) :
    R.n w * (U.c w)⁻¹ ∈ Set.range U.torus := by
  have h : (U.c w)⁻¹ * R.n w ∈ L.dual := by
    have h := L.group.mul_mem (L.group.inv_mem (E.le (U.mem w))) (R.mem w)
    change ((U.c w)⁻¹ * R.n w, w⁻¹ * w) ∈ L.group at h
    rw [inv_mul_cancel] at h
    exact h
  obtain ⟨y, hy⟩ := H.centralizer _ h (by
    intro m _ z
    rw [mul_assoc, R.action, inv_mul_eq_iff_eq_mul, ← mul_assoc, U.action]
    simp only [mul_assoc, mul_inv_cancel_left])
  refine ⟨C.dualAction w y, ?_⟩
  rw [eq_mul_inv_iff_mul_eq, ← U.action, hy, mul_inv_cancel_left]

private theorem second_range (H : U.TorusChart) (R : ReferenceSection L C U.torus U.θ) :
    E.s * L.twist⁻¹ ∈ Set.range U.torus := by
  apply H.centralizer _ E.s_mem
  intro m hm z
  have h : Commute L.twist (U.torus (angularPoint m z)) := by
    rw [Commute, SemiconjBy, R.twist, angularPoint_map, hm]
  rw [mul_assoc, h.inv_left.eq, ← mul_assoc, U.twist, angularPoint_map, hm, mul_assoc]

/-- Compare the source section with the endoscopic section in torus coordinates. -/
def comparison (H : U.TorusChart) (R : ReferenceSection L C U.torus U.θ) : Arrow.Y M M :=
  (fun w => (U.first_range R H w).choose, (U.second_range H R).choose)

theorem represents_comparison : U.Represents R.n (U.comparison H R) := by
  constructor
  · intro w
    exact (eq_mul_inv_iff_mul_eq.mp (U.first_range R H w).choose_spec).symm
  · exact (eq_mul_inv_iff_mul_eq.mp (U.second_range H R).choose_spec).symm

theorem continuous_comparison (q : ZForm M) : Continuous fun w => (U.comparison H R).1 w q := by
  obtain ⟨f, hf, he⟩ := H.coordinate q
  have h : Continuous fun w => f (R.n w * (U.c w)⁻¹) :=
    hf.comp_continuous (R.continuous.mul U.continuous_c.inv) (U.first_range R H)
  have heq : (fun w => (U.comparison H R).1 w q) = fun w => f (R.n w * (U.c w)⁻¹) := by
    funext w
    rw [← (U.first_range R H w).choose_spec, he]
    rfl
  rw [heq]
  exact h

variable {A B : Type} [CommGroup A] [MulDistribMulAction (GaloisSide ℝ) A]
  [CommGroup B] {D : Coordinates conjugation A B} {P : Presentation D M}
  (V : NormalizingSection E P.source) (T : V.TorusChart)
  (J : ReferenceSection L P.source V.torus V.θ) (X : P.Difference) (F : P.LiftMap N)

theorem comparison_cycle (ha : ∀ m, (X.q m).val = m / V.θ m)
    (hz : ∀ x, V.torus x ∈ center L.toMatrixLGroup → dualMap F.a x = 1) :
    F.arrow.dual.IsCycle (X.project F (V.comparison T J)) := by
  refine (V.represents_comparison J T).cycle X F ha T.inj (V.continuous_comparison J T) J.commute ?_
  intro w x hx
  exact hz x (hx.symm ▸ E.isCocycle.2.1 w)

/-- The same source section compares to all angular changes, with the exact
translation of the projected coordinates. -/
theorem comparison_change [Module.Finite ℤ (Additive M)] (ha : ∀ m, (X.q m).val = m / V.θ m)
    (d : D.anti) (t : M) (ht : P.r t = d.val) :
    let W := V.variedNormalizingSection X d t ha ht
    X.project F (W.comparison ⟨T.inj, T.centralizer, T.coordinate⟩ J) =
      X.project F (V.comparison T J) / F.signCycle d t ht := by
  let W := V.variedNormalizingSection X d t ha ht
  exact (V.represents_comparison J T).project_varied X F T.inj ha d t ht
    (W.represents_comparison J ⟨T.inj, T.centralizer, T.coordinate⟩)

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
