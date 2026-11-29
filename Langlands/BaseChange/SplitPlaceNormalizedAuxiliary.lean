import Langlands.BaseChange.SplitPlaceUpperTrace
import Langlands.BaseChange.SplitPlaceNormalizedHaar

/-!
# Auxiliary tests at a split place for the normalized Haar measures

`SplitPlaceNormalizedAuxiliaryStatement`: at a finite place `p` of `K` that is cyclic-shift
split in `L`, for a `σ`-stable cusp of `GL_{r+1}` over `L` with supercuspidal components above
`p` and the normalized Haar measures `TraceFormula.finiteIntegralHaar` on `GL_{r+1}(K_p)` and
`TraceFormula.finiteWeilProductHaar` on `GL_{r+1}(K_p ⊗_K L)`, there are matched arrays of
tests on which the trace of one local component is `1` (cusp-form tests) or nonzero (regular
elliptic tests) and the twisted trace of the grouped local factor is nonzero for every
intertwiner. The statement assumes `SplitTensorTwistedTraceStatement`.
`splitPlaceNormalizedAuxiliary` proves it. See the paired Markdown.
-/

noncomputable section

universe u uW

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Global Global.AdelicFunctoriality IsDedekindDomain Langlands.Automorphic
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField FiniteExtension TensorProduct BigOperators

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **Auxiliary tests at a split place for the normalized Haar measures.** Let `K L : Type u`
be number fields with `L` finite-dimensional over `K` and the adele quotient of `L` compact,
`σ : L ≃ₐ[K] L` and `p` a finite place of `K` at which `L/K` is cyclic-shift split of degree
`m + 1`. Let `T` be a cuspidal operator realization of `GL_{r+1}` over `L` with `σ`-stable
class and `P` a spectral presentation of `T` whose local components at all places above `p`
are supercuspidal. Assume `SplitTensorTwistedTraceStatement.{u, u}`. Give `K_p ⊗_K L` its
module topology over `K_p` and the groups `GL_{r+1}(K_p)`, `GL_{r+1}(K_p ⊗_K L)`,
`GL_{r+1}(K_p^{m+1})` their Borel σ-algebras. Let `μF = TraceFormula.finiteIntegralHaar K
(r + 1) p` and let `μE` be a Haar measure on `GL_{r+1}(K_p ⊗_K L)` with
`μE = TraceFormula.finiteWeilProductHaar K L (r + 1) p`. Then there are completion coordinates
`(ι, Θ)` at `p` in which `id ⊗ σ` is the cyclic shift, such that the pushforward of `μE` by `Θ`
is a split product Haar measure for `μF` and, for the first place `w₀ = ι 0`, the component
`π = splitPlaceComponent p P w₀` is supercuspidal and irreducible and, for every admissibility
proof of `π`, the grouped local factor `G = splitPlaceGroupedRep p P.localComponent` is
admissible and irreducible and:

* there is a matched array `(f, ψ, ψw, φ)` for `μF`, `μE` (`IsSplitPlaceMatchedArray`) such
  that `f` and `ψw w₀` have vanishing constant terms, `tr π(f) = 1`, and
  `tr(G(φ) ∘ A) ≠ 0` for every admissibility proof of `G` and every `id ⊗ σ`-intertwiner `A`
  of `G`;
* under `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}`, there is a matched
  array such that `f` is supported in the regular elliptic set, `φ` in the `id ⊗ σ`-elliptic
  set, `tr π(f) ≠ 0`, and `tr(G(φ) ∘ A) ≠ 0` for every admissibility proof of `G` and every
  `id ⊗ σ`-intertwiner `A` of `G`.

Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 55–57: the tests at the two split auxiliary
places of the comparison of trace formulas. -/
def SplitPlaceNormalizedAuxiliaryStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)]
    (p : Langlands.Global.FinitePlace K) (σ : L ≃ₐ[K] L)
    (m : ℕ), TraceFormula.IsCyclicShiftSplit K L (p.adicCompletion K) σ (m + 1) →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      T.isoClass.IsGaloisStable σ →
      (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsSupercuspidal) →
      SplitTensorTwistedTraceStatement.{u, u} →
    letI : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
    haveI := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
    haveI := generalLinear_t2Space_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
    ∀ (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure],
      μE = TraceFormula.finiteWeilProductHaar K L (r + 1) p →
    ∃ (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
      (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K)),
      ((∀ y i, finiteTensorMap p y (ι i) =
          algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) ∧
        ∀ y, Θ (Algebra.TensorProduct.congr
          (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
            splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y)) ∧
      IsSplitProductHaar (TraceFormula.finiteIntegralHaar K (r + 1) p)
        (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) ∧
      ∀ w₀ : FinitePlacesAbove L p, w₀ = ι 0 →
      GeneralLinear.IsSupercuspidal (splitPlaceComponent p P w₀) ∧
        (splitPlaceComponent p P w₀).IsIrreducible ∧
        ∀ hA : Langlands.IsAdmissible (splitPlaceComponent p P w₀),
          Langlands.IsAdmissible (splitPlaceGroupedRep p P.localComponent) ∧
          Representation.IsIrreducible (splitPlaceGroupedRep p P.localComponent) ∧
          (∃ (f : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
            (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
            (ψw : ∀ w : FinitePlacesAbove L p,
              SchwartzBruhat (GeneralLinear (r + 1) (w.1.adicCompletion L)))
            (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
            IsSplitPlaceMatchedArray p σ ι Θ (TraceFormula.finiteIntegralHaar K (r + 1) p) μE
                f ψ ψw φ ∧
              HasVanishingConstantTerms (f : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ) ∧
              HasVanishingConstantTerms
                (ψw w₀ : GeneralLinear (r + 1) (w₀.1.adicCompletion L) → ℂ) ∧
              Character.distribution (TraceFormula.finiteIntegralHaar K (r + 1) p)
                (splitPlaceComponent p P w₀) hA f = 1 ∧
              ∀ (hG : Langlands.IsAdmissible (splitPlaceGroupedRep p P.localComponent))
                (A : SigmaIntertwiner (Algebra.TensorProduct.congr
                  (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K)
                  σ) (r + 1) (splitPlaceGroupedRep p P.localComponent)),
                twistedDistribution μE (splitPlaceGroupedRep p P.localComponent) hG
                  A.toLinearMap φ ≠ 0) ∧
          (TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u} →
            ∃ (f : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (ψw : ∀ w : FinitePlacesAbove L p,
                SchwartzBruhat (GeneralLinear (r + 1) (w.1.adicCompletion L)))
              (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
              IsSplitPlaceMatchedArray p σ ι Θ (TraceFormula.finiteIntegralHaar K (r + 1) p) μE
                  f ψ ψw φ ∧
                IsEllipticSupported (f : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ) ∧
                IsSigmaEllipticSupported (Algebra.TensorProduct.congr
                  (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
                  (m + 1) (φ : GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L) → ℂ) ∧
                Character.distribution (TraceFormula.finiteIntegralHaar K (r + 1) p)
                  (splitPlaceComponent p P w₀) hA f ≠ 0 ∧
                ∀ (hG : Langlands.IsAdmissible (splitPlaceGroupedRep p P.localComponent))
                  (A : SigmaIntertwiner (Algebra.TensorProduct.congr
                    (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K)
                    σ) (r + 1) (splitPlaceGroupedRep p P.localComponent)),
                  twistedDistribution μE (splitPlaceGroupedRep p P.localComponent) hG
                    A.toLinearMap φ ≠ 0)

/-- Proof of `SplitPlaceNormalizedAuxiliaryStatement`: `splitPlaceAuxiliaryTests` gives the
coordinates and the matched arrays, `splitPlaceNormalizedHaar` the measure hypothesis and
`splitPlaceUpperTrace` the nonzero scalar relating the two traces. -/
theorem splitPlaceNormalizedAuxiliary : SplitPlaceNormalizedAuxiliaryStatement.{u, uW} := by
  intro K L _ _ _ _ _ _ _ p σ m hsplit r T P hst hsc H
  let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    (CompletionPadic.topologicalData p).localField
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
  have := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
  have := generalLinear_t2Space_of_finite (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
  intro μE _ hμE
  have hirr : ∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible := fun w =>
    ((LocalRealization.isSupercuspidal_iff_representation _).mp (hsc w)).1
  refine (splitPlaceAuxiliaryTests.{u, u, uW} K L p σ m hsplit r T P hst hsc).elim
    fun ι hι' => hι'.elim fun Θ haux => ?_
  have hH := (splitPlaceNormalizedHaar.{u} K L p (r + 1) (m + 1) ι Θ haux.1.1 μE hμE).2
  refine ⟨ι, Θ, haux.1, hH, fun w₀ hw₀ => ?_⟩
  have h1 := haux.2.2 w₀ hw₀
  have h2 := splitPlaceUpperTrace.{u, u, uW} K L p σ m r T P hst hirr H ι Θ haux.1.1 haux.1.2
    _ w₀ hw₀
  refine ⟨h1.1, h1.2.1, fun hA => ⟨(h2 hA).1, (h2 hA).2.1, ?_, fun HE => ?_⟩⟩
  · exact (h1.2.2 hA (TraceFormula.finiteIntegralHaar K (r + 1) p) μE hH).1.elim
      fun f hf => hf.elim fun ψ hψ => hψ.elim fun ψw hψw => hψw.elim fun φ h =>
        ⟨f, ψ, ψw, φ, h.1, h.2.1, h.2.2.1, h.2.2.2, fun hG A =>
          ((h2 hA).2.2 hG A).elim fun a ha => by
            rw [ha.2 (TraceFormula.finiteIntegralHaar K (r + 1) p) μE hH f ψ ψw φ h.1,
              h.2.2.2, mul_one]
            exact ha.1⟩
  · exact ((h1.2.2 hA (TraceFormula.finiteIntegralHaar K (r + 1) p) μE hH).2 HE).elim
      fun f hf => hf.elim fun ψ hψ => hψ.elim fun ψw hψw => hψw.elim fun φ h =>
        ⟨f, ψ, ψw, φ, h.1, h.2.1, h.2.2.1, h.2.2.2, fun hG A =>
          ((h2 hA).2.2 hG A).elim fun a ha => by
            rw [ha.2 (TraceFormula.finiteIntegralHaar K (r + 1) p) μE hH f ψ ψw φ h.1]
            exact mul_ne_zero ha.1 h.2.2.2⟩

end Langlands.BaseChange
