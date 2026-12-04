import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement

/-!
# Statement: the trace identity of a discrete series at a globalizing place

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§§8.2–8.11 and Lemma 8.13 (printed pp. 173–179), for a nonarchimedean local field `F` of
characteristic zero. Let `E/F` be a cyclic extension of degree `d` with generator `σ₀`, realized
at a finite place `v₀` of a cyclic extension `L/K` of number fields that is split at the
infinite places and has inert places of arbitrarily large norm outside every finite set. Let
`κ`, `b` and `e₀` be the local transfer data of `CyclicInductionDiscreteSeriesLiftStatement` and
`τ` an irreducible square-integrable representation of `GL_m(E)`. Then there are an irreducible
admissible unitarizable generic representation `π` of `GL_{md}(F)`, a nonzero intertwiner `A`
from `(κ ∘ det) ⊗ π` to `π` and a constant `c` with `tr τ(f) = c · tr(π(φ) ∘ A)` for every
pair of Haar measures and every matching pair `(φ, f)` with regular supports. The constant `c`
may be zero here; Henniart–Herb, §8.12, shows that it is not. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands NumberField IsDedekindDomain
open scoped TensorProduct

universe u v uV uW

/-- Henniart–Herb, §§8.2–8.11 and Lemma 8.13. The local cyclic extension `E/F` is the
completion at a finite place `v₀` of a cyclic extension `L/K` of number fields of degree `d`,
split at every infinite place of `K`, through ring isomorphisms `φ : K_{v₀} ≃ F` and
`ψ : K_{v₀} ⊗_K L ≃ E` compatible with the algebra maps and the generators, and `K` has inert
places in `L` of arbitrarily large norm outside every finite set. For every irreducible
square-integrable `τ` of `GL_m(E)` there are an irreducible admissible unitarizable generic
`π` of `GL_{md}(F)`, a nonzero `κ`-intertwiner `A` of `π` and a constant `c` such that
`tr τ(f) = c · tr(π(φ) ∘ A)` for all Haar measures and all matching Schwartz–Bruhat
functions `φ` on `GL_{md}(F)` supported in the regular semisimple set and `f` on `GL_m(E)`
supported in the elements regular semisimple in `GL_{md}(F)`. -/
def CyclicInductionDiscreteSeriesGlobalComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
      (σK : L ≃ₐ[K] L), IsCyclicAlgebra σK d →
      (∀ w : InfinitePlace K, TraceFormula.IsCyclicShiftSplit K L w.Completion σK d) →
    ∀ (v₀ : HeightOneSpectrum (𝓞 K)) (φ : v₀.adicCompletion K ≃+* F)
      (ψ : v₀.adicCompletion K ⊗[K] L ≃+* E),
      Continuous φ → Continuous φ.symm →
      (∀ a : v₀.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
      (∀ y : v₀.adicCompletion K ⊗[K] L,
        ψ (Algebra.TensorProduct.congr
            (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[v₀.adicCompletion K] _) σK y) =
          σ₀ (ψ y)) →
      (letI : TopologicalSpace (v₀.adicCompletion K ⊗[K] L) :=
        moduleTopology (v₀.adicCompletion K) (v₀.adicCompletion K ⊗[K] L)
       Continuous ψ ∧ Continuous ψ.symm) →
      (∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ),
        ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ N ≤ Ideal.absNorm v.asIdeal ∧
          (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal).IsPrime) →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ,
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      ∃ (V : Type uV) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V) (c : ℂ),
        π.IsIrreducible ∧ IsUnitarizable π ∧
        (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ' : UnitaryAdditiveCharacter F),
          Whittaker.IsGeneric ψ' r
            (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) ∧
        IsKappaIntertwiner κ π A ∧
        letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
        haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
        letI : MeasurableSpace (GeneralLinear m E) := borel _
        haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
        ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
          (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
          (φ' : SchwartzBruhat (GeneralLinear (m * d) F))
          (f : SchwartzBruhat (GeneralLinear m E)),
          IsRegularSupported φ' →
          (∀ h : GeneralLinear m E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b m h)) →
          AreKappaMatching b κ σ₀ e₀ μG μH φ' f →
            Character.distribution μH τ hτ.isAdmissible f =
              c * twistedDistribution μG π hπ A φ'

end Langlands.BaseChange
