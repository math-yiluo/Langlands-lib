import Langlands.Endoscopy.Tempered.GenericCoefficientStatement

/-! # Nonvanishing of the operator distribution before scalar removal -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v j i

/-- Only the operator on the induction with a Whittaker line needs to be
surjective. The eigenvalue on that line is left undetermined. -/
def OperatorNonvanishingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) {J : Type j} [Fintype J]
    {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    (R : ∀ b, Representation ℂ G (X b)) (hR : ∀ b, IsAdmissible (R b))
    (T : ∀ b, (R b).IntertwiningMap (R b)) (D : ∀ b, Splitting.{g,x,v,i} (R b))
    (b₀ : J), Module.finrank ℂ (functionals U χ (R b₀)) = 1 →
    (∀ b, b ≠ b₀ → ¬ Nontrivial (functionals U χ (R b))) →
    Function.Surjective (T b₀) →
    ∃ f : SchwartzBruhat G, operatorSum μ R hR T f ≠ 0 ∧
      (∀ a, theta μ D a f = if Generic D U χ a then 1 else 0) ∧
      ∀ Ω : functionals U χ (R b₀),
        Ω.val.comp (T b₀).toLinearMap = operatorSum μ R hR T f • Ω.val

end Langlands.Endoscopy.Tempered
