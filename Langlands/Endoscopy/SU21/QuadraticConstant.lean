import Langlands.Endoscopy.SU21.Induction
import Langlands.Endoscopy.SU21.NormSign

/-! # The quadratic specialization of the induction constant -/

noncomputable section

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.NonabelianSystem Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u

/-- Fourier self-duality for the canonical topology of a finite intermediate field. -/
abbrev SelfDualOn {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (F : Extension K)
    (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) : Prop :=
  letI := (fieldData K F).topology
  letI := (fieldData K F).valuativeRel
  letI := (fieldData K F).localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.field
  letI := borel F.field
  letI : BorelSpace F.field := ⟨rfl⟩
  IsSelfDual ψ dx

/-- The quadratic permutation representation splits as the trivial line and
its norm sign. With self-dual measures the ratio in induction equals the
central epsilon value of that sign. -/
def QuadraticConstantStatement {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) : Prop :=
  ∀ (e : ReciprocityFamily K) (ε : Assignment.{u,u} K), IsSystem K e ε →
    ∀ (F E : Extension K) (h : F.field ≤ E.field),
      letI : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
      letI := (fieldData K F).topology
      ∀ [Algebra.IsQuadraticExtension F.field E.field] (η : FieldCharacter K F),
        IsNormSign E.field η →
        induce K F E h (trivialLine K e E) =
          trivialLine K e F + characterClass K e F η ∧
        ∀ (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) (dz : HaarMeasure K E),
          SelfDualOn K F ψ dx → SelfDualOn K E (traceCharacter K F E h ψ) dz →
          towerLambda K e ε F E h ψ dx dz = quadraticLambda (fieldData K F) η ψ dx

end Langlands.Endoscopy.SU21
