import Langlands.Endoscopy.CoTempered.MixedRows

/-! # Inputs for representations with Arthur's action on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

/-- A representation of `GL_N(E)` whose L-parameter is a sum of conjugate-self-dual
parameters is stable under the pinned twist. -/
def ConjugateSelfDualTwistStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    {n : ℕ} {d : Fin n → ℕ} (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)),
    (∀ j, ∃ ε : ℂ, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (Y j).val ε) →
    ∀ (pos : 0 < ∑ j, d j)
      (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (rep : MixedSign.Space.{u, max u l} F E (∑ j, d j)),
    MixedOperators.HasParameter c Y rep pos →
    ∃ S : rep ≃ₗ[ℂ] rep, letI := (fieldData F E).topology
      ∀ g v, S (rep.representation g v) =
        rep.representation (glTwist σ (∑ j, d j) hσ g) (S v)

/-- An irreducible representation of `GL_N(E)` stable under the pinned twist carries an
operator intertwining the pinned twist with Arthur's normalization. -/
def TwistStableNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (_hc : letI := (fieldData F E).topology; Continuous σ)
    (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ {N : ℕ}, 0 < N → ∀ (rep : MixedSign.Space.{u, max u l} F E N),
    (letI := (fieldData F E).topology; rep.representation.IsIrreducible) →
    (∃ S : rep ≃ₗ[ℂ] rep, letI := (fieldData F E).topology
      ∀ g v, S (rep.representation g v) = rep.representation (glTwist σ N hσ g) (S v)) →
    ∃ action : rep ≃ₗ[ℂ] rep, (letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) =
        rep.representation (glTwist σ N hσ g) (action v)) ∧
      Nonempty (MixedOperators.ArthurNormalized.{u,l} σ hσ ψW rep action)

/-- The two inputs give `ArthurRowStatement`. -/
def ArthurRowReductionStatement : Prop :=
  ConjugateSelfDualTwistStatement.{u,t,l} → TwistStableNormalizationStatement.{u,l} →
    ArthurRowStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
