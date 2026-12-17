import Langlands.Endoscopy.Generic.Conjecture
import Langlands.Endoscopy.Generic.RegularTest

/-! # Generic packet induction using proper endoscopic factorizations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Tempered

universe g i s v e h j t z d o p k l

section
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] {w : WhittakerDatum F G}
    {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S] {C : P.Components S}
    (Q : SmoothPacket.{0,g,i,s,v,e} w C)

/-- The character family uses exactly the representations of the packet. -/
def SmoothPacket.characters : CharacterFamily.{g,i,v} G Q.I where
  V := Q.V
  rep := Q.π
  adm := Q.adm
  irr := Q.irr

/-- Renormalizing at a different Whittaker datum leaves the packet itself fixed. -/
def SmoothPacket.relabel (w' : WhittakerDatum F G)
    (d' : PacketPairing.{0,i,s,e} C Q.I) : SmoothPacket.{0,g,i,s,v,e} w' C where
  I := Q.I
  V := Q.V
  π := Q.π
  adm := Q.adm
  irr := Q.irr
  distinct := Q.distinct
  pairing := d'

/-- A realization of a factorization, with the packet on the lower group,
its changes of normalization, and the group transfer relation. -/
structure EndoscopicPacket (_w : WhittakerDatum F G) (x : P.centralizer) where
  factor : P.Factorization x
  H : Type h
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [topGroupH : IsTopologicalGroup H]
  [hausdorffH : T2Space H]
  [compactH : LocallyCompactSpace H]
  [tdH : TotallyDisconnectedSpace H]
  [measH : MeasurableSpace H]
  [borelH : BorelSpace H]
  ν : Measure H
  [haar : ν.IsHaarMeasure]
  T : Type t
  [groupT : Group T]
  [finiteT : Fintype T]
  components : factor.lower.Components T
  w₀ : WhittakerDatum F H
  packet : SmoothPacket.{0,h,j,t,z,d} w₀ components
  labels : WhittakerDatum F H → PacketPairing.{0,j,t,d} components packet.I
  base : labels w₀ = packet.pairing
  degree : ∀ w' b, (labels w').value b 1 = packet.pairing.value b 1
  matching : SchwartzBruhat G → SchwartzBruhat H → Prop

attribute [instance] EndoscopicPacket.groupH EndoscopicPacket.topH EndoscopicPacket.topGroupH
  EndoscopicPacket.hausdorffH EndoscopicPacket.compactH EndoscopicPacket.tdH
  EndoscopicPacket.measH EndoscopicPacket.borelH EndoscopicPacket.haar
  EndoscopicPacket.groupT EndoscopicPacket.finiteT

variable {x : P.centralizer} (D : EndoscopicPacket.{g,h,j,t,z,d} w x)

/-- The endoscopic D.1.1 input for all Whittaker data. -/
def EndoscopicPacket.LowerStrong : Prop :=
  ∀ w' : WhittakerDatum F D.H,
    SmoothConjecture w' (D.packet.relabel w' (D.labels w'))

/-- Stable weights with no dependence on a change of Whittaker datum. -/
def EndoscopicPacket.stable (b : D.packet.I) : ℂ := D.packet.pairing.value b 1

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

/-- The character identity on matching tests at `x`. -/
def EndoscopicPacket.ECR2 : Prop :=
  ∀ f f', D.matching f f' →
    D.packet.characters.weighted D.ν D.stable f' =
      Q.characters.weighted μ (fun a => Q.pairing.value a (C.proj x)) f

/-- Analytic input for one factorization. Its local field is identified
with the field of definition of both rational Whittaker data. -/
structure EndoscopicPacket.Comparison where
  R : Type p
  [finite : Fintype R]
  datum : R → WhittakerDatum F D.H
  test : RegularTest.{g,h,i,j,v,z,o,p,k,l} μ D.ν Q.characters D.packet.characters
    D.matching w.U w.χ (fun r => (datum r).U) (fun r => (datum r).χ)
  fieldEquiv : test.F ≃+* F
  continuous : Continuous fieldEquiv
  continuous_symm : Continuous fieldEquiv.symm

attribute [instance] EndoscopicPacket.Comparison.finite
end

/-- The nonarchimedean inference of D.1.2 with the geometric and analytic
inputs displayed. `realized` ranges over the constructed endoscopic packets. -/
def InductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (w : WhittakerDatum F G) {P : FiniteParameter F}
    {S : Type s} [Group S] [Fintype S] (C : P.Components S)
    (Q : SmoothPacket.{0,g,i,s,v,e} w C)
    (realized : ∀ x : P.centralizer, Set (EndoscopicPacket.{g,h,j,t,z,d} w x)),
    (∀ a : S, a ≠ 1 → ∃ x : P.centralizer, C.proj x = a ∧
      Module.End.IsSemisimple (Matrix.toLin' x.val.val)) →
    (∀ x : P.centralizer, P.Proper x →
      Module.End.IsSemisimple (Matrix.toLin' x.val.val) → (realized x).Nonempty) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ realized x,
      Nonempty (EndoscopicPacket.Comparison.{g,i,s,v,e,h,j,t,z,d,o,p,k,l} Q D μ)) →
    1 < Fintype.card Q.I →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ realized x, D.ECR2 Q μ) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ realized x, D.LowerStrong) →
    SmoothConjecture w Q

end Langlands.Endoscopy.Generic
