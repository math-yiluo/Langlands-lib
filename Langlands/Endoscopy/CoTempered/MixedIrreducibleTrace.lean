import Langlands.Endoscopy.CoTempered.MixedIrreducibleSign

/-! # The twisted character form of the sign of the single mixed block on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart MeasureTheory BaseChange
open HarmonicAnalysis

universe u t l

/-- AGIKMS Proposition 4.5.1 on `GL_N(E)`, `N = ∑ j, d j`, for the irreducible parameter
`ψ₀ = φ₀ ⊠ S₂`, as an identity of twisted characters. The binders are those of
`MixedIrreducibleSignStatement`: `src` is `π_{ψ₀}` with Arthur's action and `tgt` is
`π_{ψ̂₀}` with Arthur's action. For every Haar measure `μ` on `GL_N(E)` and every test
function `f`, the alternating twisted trace through the top degree `N - 1` of the actual
twisted Aubert complex of `src` with the pinned twist equals `MixedCross.sign lift X`, that
is `(-1)^{r(ψ₀)}`, times the twisted distribution of `tgt.action` on `tgt.rep`. -/
def MixedIrreducibleTraceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
    {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    MixedOperators.Shape (X k) → (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X)
      (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j))),
    letI := (fieldData F E).topology
    letI := (fieldData F E).valuativeRel
    letI := (fieldData F E).localField
    letI := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
    letI := (fieldData F E).generalLinearT2Space (∑ j, d j)
    letI := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
    letI := borel (GeneralLinear (∑ j, d j) E.field)
    letI : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
    ∀ (hπ : IsAdmissible tgt.rep.representation)
      (μ : Measure (GeneralLinear (∑ j, d j) E.field)) [μ.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear (∑ j, d j) E.field)),
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action
        src.twists).traceDiagram.alternating μ (∑ j, d j - 1) f =
        MixedCross.sign lift X *
          twistedDistribution μ tgt.rep.representation hπ tgt.action.toLinearMap f

/-- The terminal sign of the single mixed block follows from its twisted character form. -/
def MixedIrreducibleSignTraceReductionStatement : Prop :=
  MixedIrreducibleTraceStatement.{u,t,l} → MixedIrreducibleSignStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
