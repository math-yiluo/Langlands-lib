import Langlands.Endoscopy.CoTempered.ComponentSwapGeometry
import Langlands.Endoscopy.CoTempered.ScalarAssembly
import Langlands.Endoscopy.CoTempered.StarBoundedDistinguished

/-! # Maximal reduction from distinguished actions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates
universe u v w i g r o a l h

/-- Only the action on one summand over each inducing occurrence enters
the maximal reduction. Its verification can use different comparisons at
different occurrences of the same induction. -/
def StarDistinguishedReductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G → L.ComponentTemperedInput G →
    (∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    let B := L.table G.extension
    let R := L.ops G.extension
    ∀ U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} B G.degree, U.Assigned →
    ∀ (A : PacketCoordinates B) (Y : A.Charts R G), Factors Y →
    (∀ (x : Key G.extension), InRange G x → ∀ p : B.Presentation x,
      Normalized R p ∧ ResidualScalars R p) →
    (∀ (x : Key G.extension) (hx : InRange G x) (p : B.Presentation x),
      ∃ Z : SwapGeometry R U hx.bound hx.2 p,
        p.t = 1 → SwapGeometry.Reflection.{u,v,w,i,g,r,o,a,l,h} Z) →
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) →
    ∀ ψ, G.CoTempered ψ → R.Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
