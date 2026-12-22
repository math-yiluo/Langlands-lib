import Langlands.Endoscopy.Classification.LocalPrincipalBlockRay

/-! # Positive principal levels on a twisted general linear cut -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open Langlands.GeneralLinear HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange PrincipalCuts
universe u v w i g r o a b d

/-- At all sufficiently high principal levels, a strictly ordered block scalar
fixed by the twist gives a lift and chambers for the given Levi test. -/
def CutRayStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (s : Cuts x.G.degree) (_ : reflect s = s) (P : Y.CutLevi s),
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    let A := Aubert.ActualCutComplex.shape s
    let v := ValuativeRel.valuation E.Carrier
    Function.Involutive (D.gl x).twist →
    (∀ g, Y.X.θ g ∈ A.oppositeUnipotentSubgroup E.Carrier ↔ g ∈ A.oppositeUnipotentSubgroup E.Carrier) →
    (∀ j : ℕ, 0 < j → ∀ g, Y.X.θ g ∈ rankPrincipalLevel E.Carrier x.G.degree j ↔
      g ∈ rankPrincipalLevel E.Carrier x.G.degree j) →
    ∀ c : Fin A.length → E.Carrierˣ,
      Y.X.θ (A.blockScalar E.Carrier c) = A.blockScalar E.Carrier c →
      (∀ i j, i < j → v (c i : E.Carrier) < v (c j : E.Carrier)) →
      ∀ φ : SchwartzBruhat P.M.X, ∀ᶠ j : ℕ in atTop,
        ∃ C : P.Level φ, C.data.K.toSubgroup = rankPrincipalLevel E.Carrier x.G.degree j ∧
          P.e C.a.val = A.blockScalarLevi E.Carrier c ∧ IsCompact (C.preimage : Set P.M.X) ∧
          ∀ S : Set P.M.X, IsCompact S → (∀ h, φ h ≠ 0 → h ∈ S) →
            ∀ᶠ k : ℕ in atTop,
              let T := (fun m => C.a.val ^ k * m) '' S
              P.data.OnRay C.ambient φ (C.a.val ^ k) T ∧
                ∀ m ∈ T, P.data.chart.du.IsMulRightInvariant ∧
                  P.data.chart.Jacobian m (P.data.chart.root m ^ 2)⁻¹

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
