import Langlands.Endoscopy.CoTempered.DiagramNormalization
import Langlands.Endoscopy.CoTempered.StarEquation
import Langlands.Endoscopy.CoTempered.RadicalComparison

/-! # The graded comparison on the parameters of the scalar equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter _root_.Topology Parameter Parameter.LocalKind GenericIntertwining
open Langlands.Endoscopy.Classification Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g

namespace StarFactors
open MainDiagram
variable (X : StarFactors.{u})

/-- The given self-dual measure for the trace character. -/
abbrev measureE : SelfDualMeasure X.F X.E X.ψE := ⟨X.μ, X.selfDual⟩

/-- The two grade-one factors before conjugating the GL block. -/
abbrev mixedA := mixedFactor X.gl (associatedArtinRep X.ψ₀) X.ψE X.μ
abbrev mixedL := mixedFactor X.gl X.φπ₀ X.ψE X.μ

/-- The sign of the order difference in the conjugated presentation. -/
def orderSign : ℂ := (-1 : ℂ) ^ (artinOrder.{u,u} X.F X.E X.numerator -
  artinOrder.{u,u} X.F X.E X.denominator)

/-- The residual dualities and the infinitesimal-parameter identification. -/
def ResidualMatch : Prop :=
  let C := (weilAction X.lift).prodTrivial SL₂
  IsConjugateSelfDual (C.prodTrivial SL₂) X.ψ₀.val ∧ IsConjugateSelfDual C X.φπ₀.val ∧
  ∃ g : ComplexGL X.n, ∀ w,
    g * artinLambda X.F X.E (associatedArtinRep X.ψ₀) w = artinLambda X.F X.E X.φπ₀ w * g

variable (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF) {d : ℕ}
  (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (L : InversionFields X.ψF)

/-- Multipliers of the maximal and refined raw integrals, respectively. -/
abbrev maximalMultiplier := gradedMultiplier μ X.gl (associatedArtinRep X.ψ₀) T L
abbrev refinedMultiplier := gradedMultiplier μ X.gl X.φπ₀ T L

/-- The part shared by the maximal and refined normalizers. -/
abbrev common := commonMultiplier μ X.measureE T L (X.h.val * X.a.val * X.b.val * X.n)

end StarFactors

namespace MainDiagram

/-- The scalar inputs for specialization on a fixed reflection, in the coordinates
of the corollary. The hypotheses on the lifts refer to the same ambient element
as the two raw integrals. -/
def StarNormalizationStatement : Prop :=
  ∀ (X : StarFactors.{u}) (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {d : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {Q L U : Subgroup G} {D : OuterParabolic Q L U} (R : Reflection D)
    {M M₀ : Type g} [Group M] [TopologicalSpace M] [Group M₀] [TopologicalSpace M₀]
    {P : ParabolicModel G M} {P₀ : ParabolicModel G M₀} (w : P.Lift) (w₀ : P₀.Lift)
    (I : G → InversionFields X.ψF), w.rep = R.w → w₀.rep = R.w → X.ResidualMatch →
    let a := X.maximalMultiplier μ T (I R.w)
    let b := X.refinedMultiplier μ T (I R.w)
    let common := X.common μ T (I R.w)
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), a s = common s * X.mixedA s ∧ b s = common s * X.mixedL s ∧
      common s ≠ 0 ∧ X.mixedA s ≠ 0 ∧ X.mixedL s ≠ 0) ∧
    (fun s => X.mixedA s / X.mixedL s) = X.ratio ∧
    ExtendsAtZero X.ratio X.orderSign ∧ X.orderSign ≠ 0

end MainDiagram
end Langlands.Endoscopy.CoTempered
