import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNonvanishing

/-!
# Strict-chamber regularity and nonvanishing for tempered singleton blocks

Tempered characters have purely imaginary exponents, so the strict chamber for the
singleton intertwining integral is the strict chamber for the block parameters. This gives
regular, nonzero values of unnormalized operators over both archimedean fields. Over `ℂ`
every discrete-series block has size one, giving the same conclusion for all families of
complex discrete-series blocks.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

set_option autoImplicit false

/-- Every permutation of a tempered singleton family admits an unnormalized presentation
that is regular with nonzero value throughout the strict inversion chamber. -/
def TemperedSingletonStrictUnnormalizedNonvanishing (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (π : Blocks F (singletons N)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin N)),
      ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U ∧
        ∀ s : Fin N → ℂ,
          (∀ ij ∈ permutationInversions N σ, 0 < (s ij.1 - s ij.2).re) →
          U.IsRegularAt s ∧ U.value s ≠ 0

/-- Tempered real singleton blocks admit regular nonzero unnormalized values on the strict
inversion chamber. -/
theorem realTemperedSingletonStrictUnnormalizedNonvanishing :
    TemperedSingletonStrictUnnormalizedNonvanishing ℝ realParameterSystem := by
  intro a N π hπ σ
  choose d hmem hχ using fun i => exists_realCharacterData_of_block (π i) (hπ i).1
  have hds : IsBlockParameters realParameterSystem π (fun i => [.character (d i)]) :=
    fun i => isRealLanglandsParameter_singleton_of_mem (π i) (d i) (hmem i)
  have htemp := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  have hzero (i : Fin N) : (d i).exponent.re = 0 :=
    htemp.2 i (.character (d i)) (List.mem_singleton_self _)
  obtain ⟨U, hU, hUstrict⟩ := exists_real_singleton_presentation_regular_ne_zero
    (realParameterSystem.selfDualMeasure a) d (fun i => (hπ i).1.2) hχ hmem σ
  refine ⟨U, hU, fun s hs => hUstrict s fun ij hij => ?_⟩
  simpa only [Complex.sub_re, Complex.add_re, hzero, add_zero, sub_zero] using hs ij hij

/-- Tempered complex singleton blocks admit regular nonzero unnormalized values on the
strict inversion chamber. -/
theorem complexTemperedSingletonStrictUnnormalizedNonvanishing :
    TemperedSingletonStrictUnnormalizedNonvanishing ℂ complexParameterSystem := by
  intro a N π hπ σ
  choose d hmem hχ using fun i => exists_complexCharacterData_of_block (π i) (hπ i).1
  have hds : IsBlockParameters complexParameterSystem π (fun i => [d i]) :=
    fun i => isComplexLanglandsParameter_singleton_of_mem (π i) (d i) (hmem i)
  have htemp := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  have hzero (i : Fin N) : (d i).exponent.re = 0 :=
    htemp.2 i (d i) (List.mem_singleton_self _)
  obtain ⟨U, hU, hUstrict⟩ := exists_complex_singleton_presentation_regular_ne_zero
    (complexParameterSystem.selfDualMeasure a) d (fun i => (hπ i).1.2) hχ hmem σ
  refine ⟨U, hU, fun s hs => hUstrict s fun ij hij => ?_⟩
  simpa only [Complex.sub_re, Complex.add_re, hzero, add_zero, sub_zero] using hs ij hij

/-- A complex discrete-series family is a tempered singleton family, so it admits a
regular, nonzero unnormalized presentation for each permutation on the strict cone. -/
theorem complex_discreteStrictUnnormalizedNonvanishing (a : ℂˣ) {N : ℕ} {B : BlockShape N}
    (π : Blocks ℂ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧
      ∃ t, IsDiscreteSeriesBlock complexParameterSystem (π i) t)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ U, IsUnnormalizedPresentation (complexParameterSystem.selfDualMeasure a) σ π U ∧
      ∀ s : Fin B.length → ℂ,
        (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        U.IsRegularAt s ∧ U.value s ≠ 0 := by
  choose t x hparam hdisc _ using fun i => (hπ i).2
  have hB : B = singletons N :=
    eq_singletons_of_size_one fun i => ((hparam i).1).symm
  subst B
  refine complexTemperedSingletonStrictUnnormalizedNonvanishing a N π
    (fun i => ⟨(hπ i).1, [x i], hparam i, ?_⟩) σ
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact hdisc i

end Langlands.NormalizedIntertwining.Archimedean
