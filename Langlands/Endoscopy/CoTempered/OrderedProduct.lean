import Langlands.Endoscopy.CoTempered.OrderedLevi
import Langlands.Endoscopy.CoTempered.LeviIndex

/-! # Full Levi matching from the product of cycle and residual orbits -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open LeviIndex
open scoped Classical
universe u v k i g r o a d

namespace OrderedProduct
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w)

/-- Read each position of a cycle in its original packet coordinate.
The signed change acts at the destination. -/
def Reads (e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p) : Prop :=
  ∀ z j l, e z (T.C.pos ⟨j,l⟩) =
    SignedTensor.entry (fun b => ⇑(U.θ b)) (T.label j l).symm (T.C.change j l)
      (T.α j (z j) l)

variable (Y : D.OrderedCuts p.residual s)

/-- Compare unshifted tests in subgroup coordinates. The residual
distributions use the ordered table coordinates, so the target has the
same index change as in the residual matching relation. -/
def Matches (e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p)
    (φ : SchwartzBruhat (R.linear.Levi p))
    (h : SchwartzBruhat (T.H.X × LeviCycles.Pair D p.residual s)) : Prop :=
  ∀ γ δ, ratio D p.residual s * T.O.productSum γ
    (Hecke.TestFunction.pullback e (Distribution.partialApplySnd (OrderedResidual.source Y δ) φ)) =
    T.E.productSum γ (Hecke.TestFunction.pullback T.β.symm.toHomeomorph
      (Distribution.partialApplySnd (OrderedResidual.target Y δ) h))

end OrderedProduct

open OrderedProduct

set_option maxHeartbeats 2400000 in
/-- Construct the cycle chart. On any such chart a normalization on
unshifted matching tests supplies the ordered orbital data. -/
def OrderedProductStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K}, B.TrivialEndpoint →
    ∀ {D : B.Transfers.{u,v,k,i,g,max g r,o,a}} {R : D.Operators} {x : Key K}
      {p : B.Presentation x} (F : R.LeviFactors p) (U : R.linear.Twists p),
      R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
      ∀ (w : p.Weyl) (s : A (B.P p.residual).I) (Y : D.OrderedCuts p.residual s)
        (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w),
        (∃ e, Reads (R := R) T e) ∧
        ∀ e, Reads (R := R) T e →
          (∀ φ h, Supported D p.residual s T.H h → Matches (R := R) T Y e φ h →
            pointTrace F w s φ = pointTarget D p.residual s T.H T.stable h) →
          ∀ ε, ∃ A : OrderedLevi.Orbital.{u,v,k,i,g,r,o,a,d} F U w Y ε, A.T = T

end Langlands.Endoscopy.CoTempered
