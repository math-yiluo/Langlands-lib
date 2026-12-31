import Langlands.Endoscopy.Classification.LateInert
import Langlands.HarmonicAnalysis.Conductor

/-! # Tame characters of the upper completion at inert primes -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.CompletionPadic LocalClassField LocalFactor.RankOne
open ClassFieldTheory.Global.RelativeWeilGroup Late Weil.Local

/-- Simultaneous realization of the line formula of `LateLinesStatement` as continuous
characters of the upper field, including their exact restriction to the lower field. -/
def LateCMCharactersStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal],
    Module.finrank (FiniteCompletion K v) (FiniteCompletion E w) = 2 →
    ∀ (η : Quadratic (Wv v)), (∀ x, x ∈ η.val.ker ↔ Even (degreeAt v x).toAdd) →
    ∀ (h : Wv v ≃ₜ* localWeilGroup (padicField v))
      (j : localWeilGroup (towerPadicField v w) ≃ₜ* η.val.ker)
      (e : ReciprocityCandidate (towerPadicField v w)),
    GeometricWeilReciprocityRelation _ (towerPadicField v w).canonicalTopologicalData e →
    (∀ x, localDegree (padicField v) (h x) = degreeAt v x) →
    (∀ y, h (j y).val = completionWeilMap v w y) →
    (∀ y, degreeAt v (j y).val = localDegree (towerPadicField v w) y ^ 2) →
    ∀ {n : ℕ} (C : TameCocycle (degreeAt v) (wildAt v) n), n.Coprime (residuePrime v) →
    ∀ (m : ℕ), m ≤ n → ∀ s : Fin m → ℂˣ, (∀ a, s a ^ 2 = 1) →
    ∃ χ : Fin m → (FiniteCompletion E w)ˣ →ₜ* ℂˣ,
      (∃ z ∈ (towerPadicField v w).canonicalTopologicalData.unitSubgroup,
        Function.Injective (fun a => χ a z)) ∧
      ∀ a,
        (∀ y, χ a (reciprocityUnits (towerPadicField v w) e y) =
          C.χ (j y).val ^ a.val * s a ^ ((degreeAt v (j y).val).toAdd / 2)) ∧
        (∀ z ∈ (towerPadicField v w).canonicalTopologicalData.principalUnits 1, χ a z = 1) ∧
        (∀ z ∈ (towerPadicField v w).canonicalTopologicalData.unitSubgroup, χ a z ^ n = 1) ∧
        ∀ x : (FiniteCompletion K v)ˣ,
          χ a (Units.map (algebraMap (FiniteCompletion K v) (FiniteCompletion E w)) x) =
            if Even ((padicField v).canonicalTopologicalData.orderHom x).toAdd then 1 else s a

end Langlands.Endoscopy.Classification
