import Langlands.Endoscopy.CoTempered.StarNormalization

/-! # The comparison using only the trace character and residual dualities -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter _root_.Topology Parameter Parameter.LocalKind GenericIntertwining
open Langlands.Endoscopy.Classification Langlands.LocalFactor CommonClosure
open CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g

/-- The residual self-dualities, with no comparison of infinitesimal parameters. -/
def StarFactors.ResidualDual (X : StarFactors.{u}) : Prop :=
  let C := (MainDiagram.weilAction X.lift).prodTrivial SL₂
  IsConjugateSelfDual (C.prodTrivial SL₂) X.ψ₀.val ∧ IsConjugateSelfDual C X.φπ₀.val

namespace MainDiagram

/-- Each mixed factor separately agrees with its conjugate-block presentation.
In particular, the scalar inputs of the diagram require only the residual
self-dualities when the measure is self-dual for the trace character. -/
def TraceGammaStatement : Prop :=
  ∀ (X : StarFactors.{u}) (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {d : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {Q L U : Subgroup G} {D : OuterParabolic Q L U} (R : Reflection D)
    {M M₀ : Type g} [Group M] [TopologicalSpace M] [Group M₀] [TopologicalSpace M₀]
    {P : ParabolicModel G M} {P₀ : ParabolicModel G M₀} (w : P.Lift) (w₀ : P₀.Lift)
    (I : G → InversionFields X.ψF), w.rep = R.w → w₀.rep = R.w → X.ResidualDual →
    let a := X.maximalMultiplier μ T (I R.w)
    let b := X.refinedMultiplier μ T (I R.w)
    let common := X.common μ T (I R.w)
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), a s = common s * X.mixedA s ∧ b s = common s * X.mixedL s ∧
      common s ≠ 0 ∧ X.mixedA s ≠ 0 ∧ X.mixedL s ≠ 0) ∧
    (fun s => X.mixedA s / X.mixedL s) = X.ratio ∧
    X.mixedA = normalizedGamma.{u,u} X.F X.E X.numerator X.ψE X.μ ∧
    X.mixedL = normalizedGamma.{u,u} X.F X.E X.denominator X.ψE X.μ

end MainDiagram
end Langlands.Endoscopy.CoTempered
