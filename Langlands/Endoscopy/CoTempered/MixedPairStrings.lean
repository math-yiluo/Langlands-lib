import Langlands.Endoscopy.CoTempered.MixedPairTwisted
import Langlands.Endoscopy.TwistedGL.UnitaryStringRows

/-! # Realizing the two inducing representations by centered strings -/

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear TwistedGL MixedOperators
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure

universe u t l

/-- The two representations with the indicated Arthur parameters are unitary row
quotients for a common array of centered discrete-series strings. -/
def MixedPairStringsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (ψ : AdditiveCharacter F E)
    (_ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψ)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ {m₁ m₂ N : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
      {Y₁ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₁ j)}
      {Y₂ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₂ j)}
      (P : MixedSign.Space.{u,max u l} F E (∑ j, d₁ j))
      (Q : MixedSign.Space.{u,max u l} F E (∑ j, d₂ j))
      (h₁ : 0 < ∑ j, d₁ j) (h₂ : 0 < ∑ j, d₂ j) (h : (∑ j, d₁ j) + ∑ j, d₂ j = N),
    HasParameter.{u,t,l} c Y₁ P h₁ → HasParameter.{u,t,l} c Y₂ Q h₂ →
    let K := E.asPadicField (p := p)
    let B := BlockShape.ofPair _ _ h₁ h₂ h
    ∃ (A : Strings B) (τ : A.Series.{u,l} K), A.DiscreteSeries K τ ∧
      UnitaryRowQuotients K B A.rows (A.weightBlocks K τ) A.rowWeights
        (pairBlocks.{u,l} h₁ h₂ h P Q)

end Langlands.Endoscopy.CoTempered
