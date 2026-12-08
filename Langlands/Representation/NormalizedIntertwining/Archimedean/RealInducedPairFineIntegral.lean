import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCharacterSingletonModel
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.Archimedean.RealInducedSwapGeneric

/-!
# The four character integrals for a real induced-block swap

With the character gaps in the convergence region, composing the four
Frobenius maps gives the integral for the permutation of the two expanded
character pairs, after inserting the four lowest-mode scalars.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean BlockShape
open RealCharacterInducedSwap RealCharacterPair RealBlockFrobeniusMap RealBlockMultiplier
open RealInducedSwapGeneric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private abbrev KF (ds : List RealBlock) :=
  kFiniteFunctions (realStandardModule 4 ds) (unitaryCompact ℝ 4)

/-- The permutation interchanging the two consecutive pairs of character coordinates. -/
def realInducedPairCharacterPermutation : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2 * (Equiv.swap 2 3 * (Equiv.swap 0 1 * Equiv.swap 1 2))

/-- The two blocks of size two in the real induced-pair crossing. -/
def realInducedPairShape : BlockShape 4 where
  length := 2
  size := fun _ => 2
  positive := fun _ => by decide
  sum_eq := by decide

/-- The exchange of the two inducing blocks. -/
def realInducedPairSwap : Equiv.Perm (Fin realInducedPairShape.length) :=
  Equiv.swap (0 : Fin 2) (1 : Fin 2)

/-- Refining the exchange of the two size-two blocks gives the four-character
permutation. -/
theorem realInducedPairCharacterPermutation_eq_singletonPermutation :
    realInducedPairCharacterPermutation =
      singletonPermutation realInducedPairShape realInducedPairSwap := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

/-- The product of the lowest-mode scalars of the four character crossings. -/
def realInducedPairCharacterScalar (μ : AdditiveHaarMeasure ℝ)
    (d e : ComplexCharacterData) : ℂ :=
  realCharacterSwapScalar μ (pairParity (chA e) (chB d)).natAbs
      ((chB d).exponent - (chA e).exponent) *
    realCharacterSwapScalar μ (pairParity (chA e) (chA d)).natAbs
      ((chA d).exponent - (chA e).exponent) *
    realCharacterSwapScalar μ (pairParity (chB e) (chB d)).natAbs
      ((chB d).exponent - (chB e).exponent) *
    realCharacterSwapScalar μ (pairParity (chB e) (chA d)).natAbs
      ((chA d).exponent - (chB e).exponent)

private def characters (d e : ComplexCharacterData) : Fin 4 → RealCharacterData :=
  ![chA d, chB d, chA e, chB e]

/-- The real scalar integral over the inversion cell of the singleton shape. -/
def realSingletonCellIntegral {n : ℕ} (μ : AdditiveHaarMeasure ℝ) (ρ : Equiv.Perm (Fin n))
    (f : Langlands.GeneralLinear n ℝ → ℂ) (g : Langlands.GeneralLinear n ℝ) : ℂ :=
  ∫ x : InversionCoordinates (singletons n) ρ → ℝ,
    f (inversionIntegralArgument (B := singletons n) ρ x g) ∂(Measure.pi fun _ => μ.measure)

/-- A constant scalar can be taken out of the singleton cell integral. -/
theorem realSingletonCellIntegral_smul {n : ℕ} (μ : AdditiveHaarMeasure ℝ) (ρ : Equiv.Perm (Fin n))
    (c : ℂ) (f : Langlands.GeneralLinear n ℝ → ℂ) :
    realSingletonCellIntegral μ ρ (c • f) = c • realSingletonCellIntegral μ ρ f := by
  funext g
  simp only [realSingletonCellIntegral, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- A convergent length-additive singleton cell integral equals the iterated cell integrals. -/
theorem realSingletonCellIntegral_mul {n : ℕ} (μ : AdditiveHaarMeasure ℝ)
    {ρ τ : Equiv.Perm (Fin n)}
    (hlen : permutationInversionCount n (τ * ρ) =
      permutationInversionCount n τ + permutationInversionCount n ρ)
    {f : Langlands.GeneralLinear n ℝ → ℂ} (hf : Continuous f)
    (hint : ∀ g : Langlands.GeneralLinear n ℝ,
      Integrable (fun x : InversionCoordinates (singletons n) (τ * ρ) → ℝ =>
        f (inversionIntegralArgument (B := singletons n) (τ * ρ) x g))
        (Measure.pi fun _ => μ.measure)) :
    realSingletonCellIntegral μ (τ * ρ) f =
      realSingletonCellIntegral μ τ (realSingletonCellIntegral μ ρ f) := by
  funext g
  let B := singletons n
  let C := permutedShape B ρ
  let X := InversionCoordinates B ρ → ℝ
  let Y := InversionCoordinates C τ → ℝ
  let Z := InversionCoordinates B (τ * ρ) → ℝ
  let μX : Measure X := Measure.pi fun _ => μ.measure
  let μY : Measure Y := Measure.pi fun _ => μ.measure
  let μZ : Measure Z := Measure.pi fun _ => μ.measure
  obtain ⟨c, hc, harg⟩ := exists_measurePreserving_inversionArgument (B := B) μ hlen
  change MeasurePreserving c (μX.prod μY) μZ at hc
  let total (z : Z) := f (inversionIntegralArgument (B := B) (τ * ρ) z g)
  let fib (xy : X × Y) := f (inversionIntegralArgument (B := B) ρ xy.1
    (inversionIntegralArgument (B := C) τ xy.2 g))
  have htotal : Continuous total := hf.comp (continuous_inversionIntegralArgument _ _)
  have hcomp : total ∘ c = fib := funext fun xy => congrArg f (harg xy g)
  have hIfib : Integrable fib (μX.prod μY) := by
    rw [← hcomp]
    exact (hc.integrable_comp htotal.aestronglyMeasurable).mpr (hint g)
  have hmap : (∫ z, total z ∂μZ) = ∫ xy, (total ∘ c) xy ∂(μX.prod μY) := by
    rw [← hc.map_eq]
    exact integral_map hc.measurable.aemeasurable htotal.aestronglyMeasurable
  change (∫ z, total z ∂μZ) = ∫ y, ∫ x, fib (x, y) ∂μX ∂μY
  rw [hmap, hcomp, integral_prod_symm fib hIfib]

/-- The strict cone supplies the actual integral for the given list of real characters. -/
theorem exists_realCharacterIntertwiningIntegral {n : ℕ} (μ : AdditiveHaarMeasure ℝ)
    (cs : Fin n → RealCharacterData) (ρ : Equiv.Perm (Fin n))
    (hpos : ∀ ij ∈ permutationInversions n ρ,
      0 < ((cs ij.1).exponent - (cs ij.2).exponent).re) :
    ∃ A, IsIntertwiningIntegral (B := singletons n) μ ρ (realCharacterBlocks cs) 0 A := by
  obtain ⟨P, hP⟩ := exists_real_singleton_strictConePresentation μ cs
    (fun i => (realCharacterBlocks_isIrreducibleAdmissible cs i).2)
    (realCharacterBlocks_apply cs) (realCharacterBlocks_character_mem cs) ρ
  exact ⟨P.value 0, (hP 0 (by simpa using hpos)).2⟩

/-- An adjacent singleton cell integral is the Frobenius map times its lowest-mode scalar. -/
theorem realSingletonCellIntegral_adjacent {n : ℕ} (μ : AdditiveHaarMeasure ℝ)
    (cs : Fin n → RealCharacterData) {i j : Fin n} (hij : j.val = i.val + 1)
    (hu : 0 < ((cs i).exponent - (cs j).exponent).re) {ε : ℤ} (hε : ε = 0 ∨ ε = 1)
    {σ : ℂ}
    (h : IsBlockFrobData n ((List.ofFn cs).map RealBlock.character)
      ((List.ofFn fun k => cs (Equiv.swap i j k)).map RealBlock.character)
      i.val ε σ (genericMultiplier ((cs i).exponent - (cs j).exponent) ε))
    (f : kFiniteFunctions (realStandardModule n ((List.ofFn cs).map RealBlock.character))
      (unitaryCompact ℝ n)) :
    realSingletonCellIntegral μ (Equiv.swap i j) f.val =
      realCharacterSwapScalar μ ε.natAbs ((cs i).exponent - (cs j).exponent) •
        (blockFrobMap h f).val := by
  obtain ⟨A, hA⟩ := exists_realCharacterIntertwiningIntegral μ cs (Equiv.swap i j) (by
    rw [permutationInversions_adjacentSwap hij.symm]
    intro ij hij'
    obtain rfl := Finset.mem_singleton.mp hij'
    exact hu)
  let ff : inducedKFinite (realCharacterBlocks cs) 0 :=
    ⟨f.val, by rw [realCharacterBlocks_inducedKFinite_zero]; exact f.property⟩
  have hI : realSingletonCellIntegral μ (Equiv.swap i j) f.val = (A.val ff).val :=
    funext fun g => (hA ff g).2
  rw [hI]
  rcases hε with rfl | rfl
  · exact realCharacterBlocks_adjacentIntegral_value_eq_blockFrobMap hij μ cs rfl hu
      (ε := 0) (by decide) h f hA
  · exact realCharacterBlocks_adjacentIntegral_value_eq_blockFrobMap hij μ cs rfl hu
      (ε := 1) (by decide) h f hA

/-- The convergent integral for the real induced-block crossing in its expanded
character coordinates is the raw four-crossing map times the product of the
lowest-mode scalars. -/
theorem real_inducedPair_fineIntegral_eq_rawMap (μ : AdditiveHaarMeasure ℝ)
    (d e : ComplexCharacterData) (hpos : 0 < ((chB d).exponent - (chA e).exponent).re)
    (f : KF (source d e)) :
    realSingletonCellIntegral μ realInducedPairCharacterPermutation f.val =
      realInducedPairCharacterScalar μ d e • (rawMap d e f).val := by
  let cs := characters d e
  let w₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let w₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let w₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let ω₂ := w₂ * w₁
  let ω₃ := w₃ * ω₂
  have hre : 0 < ((chA d).exponent - (chA e).exponent).re ∧
      0 < ((chB d).exponent - (chB e).exponent).re ∧
      0 < ((chA d).exponent - (chB e).exponent).re := by
    simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re] at hpos ⊢
    have hp : (0 : ℝ) ≤ d.weight.natAbs := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ e.weight.natAbs := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith, by linarith⟩
  let f₀ : KF (expanded d e) := Submodule.inclusion (source_le_expanded d e) f
  have hf₀ : f.val ∈ inducedKFinite (realCharacterBlocks cs) 0 := by
    rw [realCharacterBlocks_inducedKFinite_zero]
    exact f₀.property
  have hConv (ρ : Equiv.Perm (Fin 4))
      (hρ : permutationInversions 4 ρ ⊆
        ({((0 : Fin 4), (2 : Fin 4)), (0, 3), (1, 2), (1, 3)} : Finset _)) :
      ∀ g : Langlands.GeneralLinear 4 ℝ,
        Integrable (fun x : InversionCoordinates (singletons 4) ρ → ℝ =>
          f.val (inversionIntegralArgument (B := singletons 4) ρ x g))
          (Measure.pi fun _ => μ.measure) := by
    obtain ⟨A, hA⟩ := exists_realCharacterIntertwiningIntegral μ cs ρ (by
      intro ij hij
      have h := hρ hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hre.1
      · exact hre.2.2
      · exact hpos
      · exact hre.2.1)
    exact fun g => (hA ⟨f.val, hf₀⟩ g).1
  have hfcont := (contMDiff_of_mem_realStandardModule f.2.1).continuous
  rw [show realInducedPairCharacterPermutation = w₁ * ω₃ from rfl,
    realSingletonCellIntegral_mul μ (ρ := ω₃) (τ := w₁) (by decide) hfcont (hConv _ (by decide)),
    realSingletonCellIntegral_mul μ (ρ := ω₂) (τ := w₃) (by decide) hfcont (hConv _ (by decide)),
    realSingletonCellIntegral_mul μ (ρ := w₁) (τ := w₂) (by decide) hfcont (hConv _ (by decide))]
  let f₁ := blockFrobMap (dataBC d e) f₀
  let f₂ := blockFrobMap (dataAC d e) f₁
  let f₃ := blockFrobMap (dataBD d e) f₂
  let c₁ := realCharacterSwapScalar μ (pairParity (chA e) (chB d)).natAbs
    ((chB d).exponent - (chA e).exponent)
  let c₂ := realCharacterSwapScalar μ (pairParity (chA e) (chA d)).natAbs
    ((chA d).exponent - (chA e).exponent)
  let c₃ := realCharacterSwapScalar μ (pairParity (chB e) (chB d)).natAbs
    ((chB d).exponent - (chB e).exponent)
  let c₄ := realCharacterSwapScalar μ (pairParity (chB e) (chA d)).natAbs
    ((chA d).exponent - (chB e).exponent)
  have h₁ := realSingletonCellIntegral_adjacent μ cs (i := 1) (j := 2) rfl hpos
    (pairParity_eq (chA e) (chB d)) (dataBC d e) f₀
  change realSingletonCellIntegral μ w₁ f₀.val = c₁ • f₁.val at h₁
  have h₂ := realSingletonCellIntegral_adjacent μ ![chA d, chA e, chB d, chB e] (i := 0) (j := 1) rfl
    hre.1 (pairParity_eq (chA e) (chA d)) (dataAC d e) f₁
  change realSingletonCellIntegral μ w₂ f₁.val = c₂ • f₂.val at h₂
  have h₃ := realSingletonCellIntegral_adjacent μ ![chA e, chA d, chB d, chB e] (i := 2) (j := 3) rfl
    hre.2.1 (pairParity_eq (chB e) (chB d)) (dataBD d e) f₂
  change realSingletonCellIntegral μ w₃ f₂.val = c₃ • f₃.val at h₃
  have h₄ := realSingletonCellIntegral_adjacent μ ![chA e, chA d, chB e, chB d] (i := 1) (j := 2) rfl
    hre.2.2 (pairParity_eq (chB e) (chA d)) (dataAD d e) f₃
  change realSingletonCellIntegral μ w₁ f₃.val = c₄ • (rawMap d e f).val at h₄
  change realSingletonCellIntegral μ w₁ (realSingletonCellIntegral μ w₃
    (realSingletonCellIntegral μ w₂ (realSingletonCellIntegral μ w₁ f₀.val))) =
      (c₁ * c₂ * c₃ * c₄) • (rawMap d e f).val
  simp only [h₁, h₂, h₃, h₄, realSingletonCellIntegral_smul]
  funext g
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
/-- The same four-crossing formula in the original two-block inversion coordinates. -/
theorem real_inducedPair_integral_eq_rawMap (μ : AdditiveHaarMeasure ℝ)
    (d e : ComplexCharacterData) (hpos : 0 < ((chB d).exponent - (chA e).exponent).re)
    (f : KF (source d e)) (g : Langlands.GeneralLinear 4 ℝ) :
    (∫ x : InversionCoordinates realInducedPairShape realInducedPairSwap → ℝ,
        f.val (inversionIntegralArgument (B := realInducedPairShape) realInducedPairSwap x g)
        ∂(Measure.pi fun _ => μ.measure)) =
      realInducedPairCharacterScalar μ d e * (rawMap d e f).val g := by
  let σ := realInducedPairSwap
  let φ (z : Langlands.GeneralLinear 4 ℝ) :=
    f.val ((weylRepresentative ℝ realInducedPairShape σ)⁻¹ * z * g)
  have hcoords := integral_inversionRadical_singletonPermutation realInducedPairShape σ ℝ μ.measure φ
  have h := congrFun (real_inducedPair_fineIntegral_eq_rawMap μ d e hpos f) g
  rw [realInducedPairCharacterPermutation_eq_singletonPermutation] at h
  refine hcoords.symm.trans ?_
  unfold φ
  rw [← weylRepresentative_singletonPermutation realInducedPairShape σ ℝ]
  exact h

end Langlands.NormalizedIntertwining.Archimedean
