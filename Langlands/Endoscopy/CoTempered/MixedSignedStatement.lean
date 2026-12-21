import Langlands.Endoscopy.CoTempered.MixedNormalized

/-! # The signed side of the mixed comparison on the ordered block models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
universe u t l

/-- The signed extension for the single mixed block, with the opposite half
twists of its swapped base in the middle. -/
def MixedSignedSingleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
      {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ j, d j)
      (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X) (β : ℂ),
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action β →
    ∃ (ext : letI := (fieldData F E).topology
        MixedTransition.Extension sub.rep.representation
          (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
          tgt.rep.representation),
      Nonempty (MixedOperators.Signed ext (glTwist σ (∑ j, d j) hσ)
        (MixedCross.sign lift X) β sub.action tgt.action)

/-- The signed extension with the other blocks, including the identification
of the inclusion with a map induced from the isolated block. -/
def MixedSignedFamilyStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
      (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X) (β : ℂ),
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action β →
    ∃ (j₀ : letI := (fieldData F E).topology
        low.rep.representation.IntertwiningMap
          (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation)
      (ι : letI := (fieldData F E).topology
        sub.rep.representation.Equiv
          (MixedOperators.pairModel h₁ h₂ h hat.rep low.rep 0 0).representation)
      (ext : letI := (fieldData F E).topology
        MixedTransition.Extension sub.rep.representation
          (MixedOperators.pairModel h₁ h₂ h hat.rep
            (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)) 0 0).representation
          tgt.rep.representation),
      (∀ x, ext.j x = MixedOperators.pairMap h₁ h₂ h hat.rep j₀ (ι x)) ∧
      Nonempty (MixedOperators.Signed ext (glTwist σ (∑ j, d j) hσ)
        (MixedCross.sign lift X) β sub.action tgt.action)

/-- Both arities of the signed extension construction. -/
def MixedSignedStatement : Prop :=
  MixedSignedSingleStatement.{u,t,l} ∧ MixedSignedFamilyStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
