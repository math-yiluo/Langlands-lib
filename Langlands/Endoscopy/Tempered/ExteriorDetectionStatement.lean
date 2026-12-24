import Langlands.Endoscopy.Outer.TwistedGenericStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Outer

universe u v w i g r o a

/-- Detection at the same representative and datum as the component action. -/
def ExteriorDatum {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) (ε : (B.group x).X) (N : Subgroup (B.group x).X) (χ : N →* ℂˣ) : Prop :=
  B.C.kind (B.P x).group = .evenO ∧ s ∉ (B.P x).family.plus ∧
  ResidualComponent B x s ε ∧ ε ∉ (B.group x).identity ∧ ε ^ 2 = 1 ∧
  N ≤ residualGroup B x ∧ Preserves ε N χ ∧ DetectsOuterGeneric B x D s ε N χ ∧
  ∀ b, AtMostOne N χ (packetRep B x b)

/-- Apply finite-family twisted transfer to the actual full packet, obtaining
the dimension bound from connected uniqueness on the matrix datum. -/
def ExteriorDetectionStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) [MeasureTheory.Measure.IsMulRightInvariant (B.group x).haar]
    {p q : ℕ} {d : Fˣ} (M : Realization B x D s p q d)
    (O : M.OrbitalData) (P : M.Descent) (ψ : AddChar F ℂ) (ϖ : Fˣ),
    Normalized F → Continuous ψ → ψ ≠ 1 → ‖ϖ.val‖ < 1 →
    EvenIndex x.G (p+q) d → B.Paired x → x.G.Tempered x.ψ → B.TemperedMembers x →
    (B.packet x).MultiplicityFree →
    (∃ t : B.S.DetTwist (B.P x).group, Nonempty (B.Action x t)) →
    s ∉ (B.P x).family.plus →
    B.index (D.E x s).split.pos.param.group = .sp p →
    B.index (D.E x s).split.neg.param.group = .sp q →
    RealizesMatching (B := B) (x := x) (D := D) (s := s) O →
    P.Geometric ϖ → P.SplitComparison O → P.LieTransfer ϖ → P.LocalLifts O ψ ϖ →
    OrdinaryCoefficients (B := B) (x := x) (D := D) (s := s) P ψ →
    M.CompactApproximation.{g,r} P ψ →
    (∀ (h : M.radical ≤ residualGroup B x)
      (V : Type r) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (residualGroup B x) V),
      IsAdmissible ρ → ρ.IsIrreducible →
      AtMostOne (M.radical.subgroupOf (residualGroup B x))
        ((M.character ψ).comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) ρ) →
    ExteriorDatum B x D s M.epsilon M.radical (M.character ψ)

end Langlands.Endoscopy.Tempered
