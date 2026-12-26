import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.Endoscopy.Tempered.ChartTransferStatement
import Langlands.Endoscopy.Tempered.PacketOrbitsStatement
import Langlands.Endoscopy.Tempered.ProjectedProductStatement

/-! # Ordered orbital equations on the identity components -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Generic TraceFormula
open QuotientIntegration BaseChange MulAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w i g r o a h j k l

namespace TablePlace

/-- The group coordinates and a change of representative carry the quotient
measure of the connected class to the quotient measure of the full term. -/
def Moved (L : LocalGroup.{g}) {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (c : H ≃ₜ* connected L) (y : H)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y)))
    (X : letI := L.conjugation
         OrbitTerm (LocalGroup.Cut.measure L L.identity) L.X) : Prop :=
  letI := L.conjugation
  letI := X.space
  ∃ w : connected L, X.x = (w⁻¹ * c y * w : connected L).val ∧
    ∃ e : LeftQuotient (twistedCentralizer (MonoidHom.id H) y) ≃ₜ
        LeftQuotient (stabilizer (connected L) X.x),
      ν.map e = X.ν ∧ ∀ z : H, e (Quotient.mk _ z) = Quotient.mk _ (w⁻¹ * c z)

/-- The connected list indexes precisely the terms of the full row supported
on the identity component. -/
def ComponentRows (L : LocalGroup.{g}) {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (c : H ≃ₜ* connected L) {I : Type i} (O : I → L.ConjugacyRow)
    (T : TwistedTransferDatum.{h,i,j} H (MonoidHom.id H) I) : Prop :=
  letI := L.conjugation
  ∀ γ, ∃ σ : T.Rep γ ↪ Fin (O γ).count,
    (∀ b, ((O γ).term b).x ∈ connected L ↔ b ∈ Set.range σ) ∧
    ∀ b, let y := T.rep γ b
         let X := (O γ).term (σ b)
         X.weight = T.factor γ y ∧ Moved L c y (T.quotientMeasure y) X

end TablePlace
open TablePlace ChartRows

/-- When full matching on supported tests is given by ordered orbital rows,
transport of their individual classes gives the connected matching equations
on arbitrary product tests. -/
def PacketChartStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a})
    (O : LocalGroup.OrderedOrbits (P.B.group P.x) P.positiveGroup P.negativeGroup)
    {H K : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (c : H ≃ₜ* connected P.positiveGroup) (d : K ≃ₜ* connected P.negativeGroup)
    (T : TwistedTransferDatum.{g,g,j} P.H (MonoidHom.id P.H) O.Regular)
    (A : TwistedTransferDatum.{h,g,k} H (MonoidHom.id H) O.Regular)
    (B : TwistedTransferDatum.{h,g,l} K (MonoidHom.id K) O.Regular),
    (∀ f : SchwartzBruhat (P.B.group P.x).X, Function.support f ⊆ (P.H : Set (P.B.group P.x).X) →
      ∀ s : SchwartzBruhat (P.positiveGroup.X × P.negativeGroup.X),
        Function.support s ⊆ (P.orderedPair : Set (P.positiveGroup.X × P.negativeGroup.X)) →
        (P.pair.transfer.matching _ _ _ P.pair.xi f s ↔ O.Matches f s)) →
    ComponentRows (P.B.group P.x) (.refl _) O.source T →
    ComponentRows P.positiveGroup c O.pos A → ComponentRows P.negativeGroup d O.neg B →
    Converges T ∧ ∃ (hA : Converges A) (hB : Converges B), ∀ f s,
      P.chartMatches (factorChart P.positiveGroup P.negativeGroup c d) f s ↔
        ∀ γ, ordinarySum T γ f =
          Distribution.tensor (distribution A hA γ) (distribution B hB γ) s

end Langlands.Endoscopy.Tempered
