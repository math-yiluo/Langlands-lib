import Langlands.Endoscopy.Weighted.IntegralPolynomialFibre
import Langlands.Endoscopy.Weighted.TameJacobianBound
import Langlands.Endoscopy.Weighted.DiagonalBaseRamification

/-! # Quadratic ramification at a simple endoscopic zero -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "A" => B.twist.P.rationalPatch true
local notation "I" => Fin (Module.finrank ℤ D.X)

variable (b : Module.Basis (Fin (Module.finrank ℤ D.X)) ℤ D.X)

/-- The integral lift in lattice coordinates. -/
def integralCoordinates : I → integralClosure A U.T := fun i => U.lift.integralVector (b i)

theorem evaluate_invariant (z : toralInvariants B.k R.endoscopicDatum) :
    aeval (fun j => (U.integralCoordinates b j : U.T)) (toralCoordinates B.k b z.val) =
      B.twist.P.genericPoint true U.T B.data.T x z := by
  have he : (R.endoscopicChart.lift B.k U.lift.vector).comp (toralCoordinates B.k b).symm.toAlgHom =
      aeval (fun j => (U.integralCoordinates b j : U.T)) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    change R.endoscopicChart.lift B.k U.lift.vector ((toralCoordinates B.k b).symm (X i)) = _
    rw [← toralCoordinates_linear B.k b i, AlgEquiv.symm_apply_apply]
    exact R.endoscopicChart.lift_linear B.k U.lift.vector (b i)
  rw [← he, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply, ← U.lift.image]
  rfl

theorem polynomial_fibre (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    IntegralPolynomialFibre E (B.data.T.polynomial b) (U.integralCoordinates b)
      (fun i => B.twist.P.sectionComponent true (x i)) := by
  constructor
  · intro g hg
    apply U.coverWeyl_injective
    rw [map_one]
    apply Subtype.ext
    have hw : IsUnit (Nat.card D.datum.weylGroup : U.T) := by
      simpa using hW.map (algebraMap B.k U.T)
    apply toralRegular_free U.lift.vector U.lift.regular hw _ (U.coverWeyl g).property
    have hh : U.lift.vector.comp (U.coverWeyl g).val.toLinearMap = U.lift.vector := by
      apply b.ext
      intro i
      exact (U.lift.descent.evaluate (g.restrictScalars F) (b i)).trans (hg i)
    exact fun χ => DFunLike.congr_fun hh χ
  · intro i
    exact (U.evaluate_invariant b (B.data.T.equiv (X i))).trans
      (B.twist.P.genericPoint_generator true U.T B.data.T x i)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

local notation "C" => B.twist.P.deckFixed true

theorem ramification_eq_two (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    chartRamificationIdx q = 2 := by
  let b := Module.finBasis ℤ D.X
  have hw : IsUnit (Nat.card R.endoscopicDatum.weylGroup : B.k) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom B.k) R.endoscopicChart.weyl_card_dvd) hW
  have hub : chartRamificationIdx q ≤ 2 := by
    refine (U.polynomial_fibre b hW).ramification_le_two q _ hs _
      (tameJacobianBound_of_unit B.data.T hw b) ?_
    rw [U.evaluate_invariant b]
    let y := fun i => B.twist.P.sectionComponent true (x i)
    change _ = IsScalarTower.toAlgHom B.k A U.T (aeval y (R.endoscopicDiscriminant B.data.T))
    rw [comp_aeval_apply]
    rfl
  have hp : 0 < chartRamificationIdx q := by
    rw [U.ramification_eq_card q]
    exact Nat.card_pos
  obtain ⟨j, hj⟩ := U.even_ramification_of_simple q hs
  omega

theorem baseRamification_eq_two (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    baseRamificationIdx q C = 2 :=
  (U.baseRamification_eq q).trans (U.ramification_eq_two q hW hs)

theorem inertia_card_eq_two (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hs : SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x)) :
    Nat.card (q.inertia Gal(U.T/E)) = 2 :=
  (U.ramification_eq_card q).symm.trans (U.ramification_eq_two q hW hs)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
