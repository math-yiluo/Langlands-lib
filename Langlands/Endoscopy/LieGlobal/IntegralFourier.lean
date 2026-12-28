import Langlands.Endoscopy.LieGlobal.IntegralDuality
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # Unramified Fourier normalization for rational lattices -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.SchwartzBruhatProof
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u w t s

/-- At almost all places, the canonical self-dual Haar measure gives
the integral lattice volume one and Fourier transformation fixes its
indicator. The same finite set of exceptions works for all local models. -/
def IntegralFourierStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    (ψ : AddChar (Adeles k) ℂ) (hψ : IsStandardAdditiveCharacter k ψ)
    {V : Type w} [AddCommGroup V] [Module k V]
    {ι : Type s} [Fintype ι] (b : Module.Basis ι k V)
    (B : LinearMap.BilinForm k V), B.IsSymm → B.Nondegenerate →
    ∀ᶠ v : FinitePlace k in Filter.cofinite,
      ∀ {E : Type t} [AddCommGroup E] [Module (FiniteCompletion k v) E]
        [TopologicalSpace E] [IsModuleTopology (FiniteCompletion k v) E]
        [MeasurableSpace E] [BorelSpace E]
        (e : (FiniteCompletion k v ⊗[k] V) ≃ₗ[FiniteCompletion k v] E)
        (C : LinearMap.BilinForm (FiniteCompletion k v) E),
        (∀ x y : V, C (e (1 ⊗ₜ[k] x)) (e (1 ⊗ₜ[k] y)) =
          algebraMap k (FiniteCompletion k v) (B x y)) →
        let a := (b.baseChange (FiniteCompletion k v)).map e
        let L := {x : E | ∀ i, a.repr x i ∈ v.adicCompletionIntegers k}
        let f := L.indicator (1 : E → ℂ)
        let χ := pairingCharacter (localComponent ψ hψ v) C
        let μ := selfDualMeasure χ
        μ.IsAddHaarMeasure ∧ μ L = 1 ∧
          f ∈ schwartzBruhatSubmodule E ∧ bicharacterFourier μ χ f = f

end Langlands.Endoscopy.LieGlobal
