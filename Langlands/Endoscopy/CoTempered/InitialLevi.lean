import Langlands.Endoscopy.Classification.LocalAubertInvolution
import Langlands.Representation.Aubert.General.CanonicalRationalStructure

/-! # Signed action of the standard Levi operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open Aubert.General Aubert.General.RationalPointFamily
open scoped Classical CategoryTheory.MonObj

universe u r

/-- The actual standard Levi operator is involutive. After any change of group,
including conjugation to an associated Levi, it acts injectively by signed simples. -/
def InitialLeviStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : LocalGroup.RationalChart k) (J : Finset D.Roots),
    let DL := canonicalRationalLeviAlternatingOperator.{u,r} D.reductive D.i D.ν D.maximal
      D.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J
    Function.Involutive DL ∧
    ∀ {R : Type u} [Group R] [TopologicalSpace R] (e : R ≃ₜ* levi D.i D.ν J),
      let A := (FiniteLengthGrothendieckGroup.pullback e).comp DL
      Function.Injective A ∧
      ∀ c : IrreducibleIsoClass.{0,u,max (u+1) r} ℂ (levi D.i D.ν J),
        ∃ d : IrreducibleIsoClass.{0,u,max (u+1) r} ℂ R,
          A (ofClass ℂ _ c.toFiniteLengthIsoClass) = ofClass ℂ R d.toFiniteLengthIsoClass ∨
          A (ofClass ℂ _ c.toFiniteLengthIsoClass) = -ofClass ℂ R d.toFiniteLengthIsoClass

end Langlands.Endoscopy.CoTempered
