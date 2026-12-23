import Langlands.Endoscopy.CoTempered.MixedNormalized
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Group.GL.LocalFieldTopology

/-! # The twisted character of `Î_{ψ₀}` in the mixed comparison on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart MeasureTheory BaseChange

universe u t l g₀ u₀ v₀ w₀

namespace MixedOperators

/-- An operator `M` on the space of `I` intertwines `I` with its twist by `θ`, and for every
Haar measure its twisted distribution is the sum of the twisted distributions of `S` on `δ`
and of `A` on `π`. -/
def TwistedTraceSum {G : Type g₀} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
    {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
    (θ : G ≃* G) (δ : Representation ℂ G U) (I : Representation ℂ G V)
    (π : Representation ℂ G W) (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W) : Prop :=
  ∃ M : Module.End ℂ V, (∀ g x, M (I g x) = I (θ g) (M x)) ∧
    ∀ (hI : IsAdmissible I) (hδ : IsAdmissible δ) (hπ : IsAdmissible π)
      (μ : Measure G) [μ.IsHaarMeasure],
      twistedDistribution μ I hI M =
        twistedDistribution μ δ hδ S.toLinearMap + twistedDistribution μ π hπ A.toLinearMap

end MixedOperators

/-- AGIKMS Proposition 4.5.2, proof: the twisted character identity
`Î_{ψ₀} ⊠ θ̂_W = π_{ψ₀ᴬ} ⊠ θ_A + π_{ψ̂₀} ⊠ θ_A` on `GL_N(E)`, `N = ∑ j, d j`. Let `X` be a
family over `Fin 1` whose block `X k = φ₀ ⊠ S₂` has the shape `MixedOperators.Shape`, with the
parity, the pinned twist `σ`, `ψW` and the full correspondence `c` of
`MixedNormalizedSingleStatement`. Let `tgt`, `sub` and `base` be Arthur rows of
`swapRep (X k)`, of `diagonalA (X k)` and of `swapRep φ₀`, and let `Î₀` be the normalized
induction of `base|det|^{-1/2} ⊠ base|det|^{1/2}`. Then some operator `M` on `Î₀` intertwining
the pinned twist has, for every Haar measure, twisted distribution the sum of the twisted
distributions of Arthur's actions on `sub` and on `tgt`. -/
def MixedHatTraceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
    {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ j, d j),
    letI := (fieldData F E).topology
    letI := (fieldData F E).valuativeRel
    letI := (fieldData F E).localField
    letI := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
    letI := (fieldData F E).generalLinearT2Space (∑ j, d j)
    letI := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
    letI := borel (GeneralLinear (∑ j, d j) E.field)
    letI : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
    MixedOperators.TwistedTraceSum (glTwist σ (∑ j, d j) hσ) sub.rep.representation
      (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
      tgt.rep.representation sub.action tgt.action

/-- The single-block normalized side of the mixed comparison follows from the twisted
character identity on `Î_{ψ₀}`. -/
def MixedNormalizedSingleReductionStatement : Prop :=
  MixedHatTraceStatement.{u,t,l} → MixedNormalizedSingleStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
