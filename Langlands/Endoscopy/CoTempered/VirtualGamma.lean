import Langlands.Endoscopy.CoTempered.StandardParameter
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Endoscopy.Parameter.SumGamma
import Mathlib.RepresentationTheory.Semisimple

/-! # Normalized gamma quotients of virtual L-parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Filter _root_.Topology StandardParameter

universe u v

/-- Tensor both parameters by the same representation before taking their gamma quotient. -/
def tensorGammaRatio {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {k n : ℕ} (δ : LRep nonarchimedean (weilSubgroup F E) k)
    (φ ρ : LRep nonarchimedean (weilSubgroup F E) n)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (z : ℂ) : ℂ :=
  normalizedGamma.{u,v} F E (tensorL δ φ) ψ μ z /
    normalizedGamma.{u,v} F E (tensorL δ ρ) ψ μ z

/-- Equality of two character differences implies equality of gamma quotient germs
after tensoring by any fixed L-representation. A reduction to degree zero gives one. -/
def VirtualGammaStatement : Prop :=
  SumGammaStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F),
    (∀ {b : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) b),
      (matrixObject φ.val).representation.IsSemisimpleRepresentation) →
    ∀ {k n m : ℕ} (δ : LRep nonarchimedean (weilSubgroup F E) k)
      (φ ρ : LRep nonarchimedean (weilSubgroup F E) n)
      (φ' ρ' : LRep nonarchimedean (weilSubgroup F E) m),
    (∀ t, character φ t - character φ' t = character ρ t - character ρ' t) →
    ∀ (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (z : ℂ),
      (tensorGammaRatio.{u,v} δ φ ρ ψ μ =ᶠ[𝓝[≠] z] tensorGammaRatio.{u,v} δ φ' ρ' ψ μ) ∧
      (m = 0 → ∀ᶠ w in 𝓝[≠] z, tensorGammaRatio.{u,v} δ φ ρ ψ μ w = 1)

end Langlands.Endoscopy.CoTempered
