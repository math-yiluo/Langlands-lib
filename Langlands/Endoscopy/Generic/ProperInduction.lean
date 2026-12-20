import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Generic.Induction
import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Endoscopy.Generic.Factorization

/-! # The proper endoscopic step for a nonarchimedean tempered packet -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Parameter

universe g i s v e h j t z d o p k l r b

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] {w : WhittakerDatum F G}
    {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S] {C : P.Components S}

/-- Constructed packets for the endoscopic factorizations. Coverage is by
image in the ambient L-group, allowing a change of model on the lower group. -/
structure ProperPackets (w : WhittakerDatum F G) (P : FiniteParameter F) where
  packets : ∀ x : P.centralizer, Set (EndoscopicPacket.{g,h,j,t,z,d} w x)
  covers : ∀ x : P.centralizer, P.Proper x → ∀ E : P.Factorization x,
    ∃ D ∈ packets x, Set.range D.factor.ξ = Set.range E.ξ

/-- Local analytic data in a fixed normalization, independent of ECR2
and of the generic members on either side. -/
structure EndoscopicPacket.Germs [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (Q : SmoothPacket.{0,g,i,s,v,e} w C) {x : P.centralizer}
    (D : EndoscopicPacket.{g,h,j,t,z,d} w x) (μ : Measure G) [μ.IsHaarMeasure] where
  [regular : D.ν.Regular]
  [right : D.ν.IsMulRightInvariant]
  ψ : UnitaryAdditiveCharacter F
  O : Type o
  [finiteO : Fintype O]
  R : Type p
  [finite : Fintype R]
  datum : R → WhittakerDatum F D.H
  test : GermComparison.{g,h,i,j,v,z,o,p,k,l,r,b} ψ μ D.ν Q.characters D.packet.characters
    D.matching w.U w.χ O (fun a => (datum a).U) (fun a => (datum a).χ)

/-- The nonarchimedean implication of D.1.2 for an algebraic dual group,
with the local hypotheses on the two character germs made explicit. -/
def ProperInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    (w : WhittakerDatum F G) {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S]
    (C : P.Components S) (Q : SmoothPacket.{0,g,i,s,v,e} w C)
    (A : ProperPackets.{g,h,j,t,z,d} w P), P.L.Algebraic →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x,
      Nonempty (EndoscopicPacket.Germs.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b} Q D μ)) →
    1 < Fintype.card Q.I →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.ECR2 Q μ) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.LowerStrong) →
    SmoothConjecture w Q

end Langlands.Endoscopy.Generic
