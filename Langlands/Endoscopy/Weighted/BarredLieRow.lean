import Langlands.Endoscopy.Weighted.EllipticLiftCenters
import Langlands.Endoscopy.Weighted.LiftInversionProof
import Langlands.Endoscopy.Weighted.RegularSupport
import Langlands.Endoscopy.Weighted.StandardTransfer

/-! # Specializing the ordinary Lie identity in the barred sum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe t v w i j k

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type} [Group Γ] [Finite Γ]
  {B : BasedDatum.{0,0,0}} {D : EndoscopicLifts (DualTorus B)}

/-- An ordinary Lie diagram for a barred Levi. The standard identity is
indexed at the inverse dual point. All lifts are evaluated by restriction
from the single regular parameter `b`. -/
structure BarredLieRow (π : UnramifiedQuotient F Γ) (P : PlacedInduction B Γ D) where
  ρ : Γ →* P.G.datum.datum.Aut
  σ : Γ →* P.G.datum.datum.Aut
  S : Set P.G.datum.I
  M : Set P.G.datum.I
  α : Type
  ι : Type
  [finite : Fintype ι]
  A : StandardDiagram.{0,0,0,0,0,0,0,0,0,0} ρ σ S M α ι
  X : StandardDiagram.Realization.{v,w,i,j,k,0,t,0,0,0,0,0,0,0,0,0} A π
  b : RegularParameter π ρ S
  lifts : D.inverse.inducedElliptic ≃ ι
  datum : ∀ q, A.H (A.node (lifts (D.invertElliptic q))) = (P.Gs q.val).datum
  levi : A.leviIndex = D.inverse.leviIndex
  ambient : ∀ q, A.ambientIndex (lifts q) = D.inverse.ambientIndex q

attribute [instance] BarredLieRow.finite

namespace BarredLieRow

variable {π : UnramifiedQuotient F Γ} {P : PlacedInduction B Γ D} (R : BarredLieRow π P)

/-- The standard input over the whole regular locus of this realization. -/
def AllRegular : Prop := ∀ b, R.X.Equation b

/-- The lifting equivalence in the convention of the barred sum. -/
def index : D.inducedElliptic ≃ R.ι := D.invertElliptic.trans R.lifts

def stable (q : D.inducedElliptic) : ℂ := R.X.stable R.b (R.A.node (R.index q))

theorem coefficient (q : D.inducedElliptic) :
    (D.coefficient q : ℂ) =
      (R.A.leviIndex : ℂ) * (R.A.ambientIndex (R.index q) : ℂ)⁻¹ := by
  rw [← D.coefficient_invertElliptic q, EndoscopicLifts.coefficient, R.levi,
    show R.index q = R.lifts (D.invertElliptic q) from rfl, R.ambient]
  simp [div_eq_mul_inv]

/-- Invert the parameters, reindex the sum and specialize the Lie input. -/
theorem weighted_eq [Fintype D.inducedElliptic] (h : R.AllRegular) :
    R.X.weighted R.b = endoscopicRegularSum D R.stable := by
  have hb := h R.b
  unfold StandardDiagram.Realization.Equation at hb
  rw [hb, ← R.index.sum_comp (fun a => (R.A.ambientIndex a : ℂ)⁻¹ *
    R.X.stable R.b (R.A.node a)), Finset.mul_sum]
  unfold endoscopicRegularSum
  apply Finset.sum_congr rfl
  intro q _
  rw [R.coefficient, mul_assoc]
  rfl

end BarredLieRow
end Langlands.Endoscopy.Weighted
