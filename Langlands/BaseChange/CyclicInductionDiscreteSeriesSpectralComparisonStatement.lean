import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement

/-!
# Statement: the Galois-averaged trace identity at a globalizing place

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§§8.2–8.11 and Lemma 8.13 (printed pp. 173–179), the global part of the argument in an adapted
form, for a
nonarchimedean local field `F` of characteristic zero. The data are those of
`CyclicInductionDiscreteSeriesGlobalComparisonStatement`: a cyclic extension `E/F` of degree
`d` with generator `σ₀`, realized at a finite place `v₀` of a cyclic extension `L/K` of number
fields that is split at the infinite places and has inert places of arbitrarily large norm
outside every finite set, the transfer data `κ`, `b`, `e₀`, and an irreducible
square-integrable representation `τ` of `GL_m(E)`. For some Haar measures, either the sum of
the traces of the conjugates `τ ∘ GL_m(σ₀^j)`, `j < d`, at `f` is `c · tr(π(φ) ∘ A)` for an
irreducible unitarizable generic `π` of `GL_{md}(F)` with a nonzero `κ`-intertwiner `A`, for
all matching pairs `(φ, f)` with regular supports, or that sum vanishes for all such pairs.
This module states the proposition and does not prove it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands NumberField IsDedekindDomain
open scoped TensorProduct

universe u v uV uW

/-- A form of the comparison of Henniart–Herb, §§8.2–8.11 and Lemma 8.13, that keeps the sum of
the traces of the Galois conjugates of `τ` and allows that no cuspidal representation over `K`
occurs (an adaptation of the printed argument; see the paired Markdown). With the
data of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`, there are Haar measures `μG`
on `GL_{md}(F)` and `μH` on `GL_m(E)` such that, writing `Σ(f)` for the sum over `j < d` of the
traces at `f` of `τ ∘ GL_m(σ₀^j)` (`σ₀^j` applied to the matrix entries), either there are an
irreducible admissible unitarizable generic `π` of `GL_{md}(F)`, a nonzero `κ`-intertwiner `A`
of `π` and a constant `c` with `Σ(f) = c · tr(π(φ) ∘ A)`, or `Σ(f) = 0`, in both cases for all
matching Schwartz–Bruhat functions `φ` on `GL_{md}(F)` supported in the regular semisimple set
and `f` on `GL_m(E)` supported in the elements regular semisimple in `GL_{md}(F)`. -/
def CyclicInductionDiscreteSeriesSpectralComparisonStatement : Prop :=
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
      τ.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∃ (μG : Measure (GeneralLinear (m * d) F)) (_ : μG.IsHaarMeasure)
        (μH : Measure (GeneralLinear m E)) (_ : μH.IsHaarMeasure)
        (hτσ : ∀ j : Fin d, IsAdmissible
          (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))),
        (∃ (V : Type uV) (_ : AddCommGroup V) (_ : Module ℂ V)
          (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
          (A : Module.End ℂ V) (c : ℂ),
          π.IsIrreducible ∧ IsUnitarizable π ∧
          (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ' : UnitaryAdditiveCharacter F),
            Whittaker.IsGeneric ψ' r
              (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) ∧
          IsKappaIntertwiner κ π A ∧
          ∀ (φ' : SchwartzBruhat (GeneralLinear (m * d) F))
            (f : SchwartzBruhat (GeneralLinear m E)),
            IsRegularSupported φ' →
            (∀ h : GeneralLinear m E, f h ≠ 0 →
              IsRegularSemisimple (restrictionEmbedding b m h)) →
            AreKappaMatching b κ σ₀ e₀ μG μH φ' f →
              ∑ j : Fin d, Character.distribution μH
                  (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))
                  (hτσ j) f =
                c * twistedDistribution μG π hπ A φ') ∨
        ∀ (φ' : SchwartzBruhat (GeneralLinear (m * d) F))
          (f : SchwartzBruhat (GeneralLinear m E)),
          IsRegularSupported φ' →
          (∀ h : GeneralLinear m E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b m h)) →
          AreKappaMatching b κ σ₀ e₀ μG μH φ' f →
            ∑ j : Fin d, Character.distribution μH
                (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))
                (hτσ j) f = 0

end Langlands.BaseChange
