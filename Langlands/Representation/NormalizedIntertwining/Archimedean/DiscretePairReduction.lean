import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscretePairHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation

/-!
# Scalar normalization for two archimedean discrete series

For the identity permutation the integral is evaluation and the normalizing products are
empty. For discrete parameters the reciprocal pair L-factors are nonzero off the real lattice
in Mœglin–Waldspurger, Lemma I.4 (ii).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- On two blocks, a permutation is either the identity or the adjacent swap. -/
theorem pair_perm_eq_one_or_swap {n : ℕ} (hn : n = 2)
    (σ : Equiv.Perm (Fin n)) :
    ∃ (i j : Fin n), (j : ℕ) = (i : ℕ) + 1 ∧ (σ = 1 ∨ σ = Equiv.swap i j) := by
  subst n
  refine ⟨0, 1, rfl, ?_⟩
  have hfin (b : Fin 2) : b = 0 ∨ b = 1 := by
    fin_cases b <;> simp
  rcases hfin (σ 0) with h₀ | h₀
  · left
    have h₁ : σ 1 = 1 := (hfin (σ 1)).resolve_left fun h => by
      have he := σ.injective (h.trans h₀.symm)
      omega
    apply Equiv.ext
    intro a
    fin_cases a <;> assumption
  · right
    have h₁ : σ 1 = 0 := (hfin (σ 1)).resolve_right fun h => by
      have he := σ.injective (h.trans h₀.symm)
      omega
    apply Equiv.ext
    intro a
    fin_cases a
    · change σ 0 = Equiv.swap (0 : Fin 2) 1 0
      rwa [Equiv.swap_apply_left]
    · change σ 1 = Equiv.swap (0 : Fin 2) 1 1
      rwa [Equiv.swap_apply_right]

variable [MeasurableSpace F]

/-- The unnormalized operator of the identity is the identity with denominator one. -/
theorem exists_identity_unnormalized (μ : AdditiveHaarMeasure F) (π : Blocks F B) :
    ∃ P : MeromorphicFamily π (permutedBlocks 1 π) id (permutedParameter 1),
      IsUnnormalizedPresentation μ 1 π P ∧ ∀ t, P.den t = 1 :=
  ⟨identityPresentation π, identityPresentation_isUnnormalized μ π, fun _ => rfl⟩

private theorem avoid_real_gamma_poles {z e : ℂ} (he : e.re = 0) (p : ℕ)
    (hz : ∀ l : ℤ, z.re ≠ l) (n : ℕ) :
    z + (e + (p : ℂ)) ≠ -(2 * (n : ℂ)) := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  have hInt : z.re = ((-(2 * (n : ℤ)) - (p : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact hz _ hInt

private theorem avoid_complex_gamma_poles {z e : ℂ} {a b k : ℤ} (he : e.re = 0)
    (hk : ∃ l : ℤ, k + (a + b) = 2 * l)
    (hz : ∀ l : ℤ, z.re - ((a : ℝ) / 2 + (b : ℝ) / 2) ≠ l) (n : ℕ) :
    z + (e + (k.natAbs : ℂ) / 2) ≠ -(n : ℂ) := by
  obtain ⟨l, hl⟩ := hk
  have habs : ∃ l : ℤ, (k.natAbs : ℤ) + (a + b) = 2 * l := by
    rw [Int.natCast_natAbs, abs_eq_max_neg]
    rcases le_total (-k) k with h | h
    · exact ⟨l, by rwa [max_eq_left h]⟩
    · exact ⟨l - k, by rw [max_eq_right h]; omega⟩
  obtain ⟨r, hr⟩ := habs
  have hr' := congrArg (Int.cast : ℤ → ℝ) hr
  push_cast at hr'
  intro h
  have hRe := congrArg Complex.re h
  simp [he] at hRe
  apply hz (-(n : ℤ) - r)
  push_cast
  linarith

open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock)

/-- The real pair L-factor has no pole off the lattice attached to the two discrete
parameters. -/
theorem realDiscretePair_denominator_ne_zero (x y : RealBlock) (z : ℂ)
    (hx : realParameterSystem.IsDiscrete x) (hy : realParameterSystem.IsDiscrete y)
    (hz : ∀ l : ℤ, z.re - (realDiscreteParameter x + realDiscreteParameter y) ≠ l) :
    (realPairLFactor [x] [dualBlock y]).denominator z ≠ 0 := by
  cases x with
  | character x =>
    have hx : x.exponent.re = 0 := hx.1
    cases y with
    | character y =>
      have hy : y.exponent.re = 0 := hy.1
      have h n := avoid_real_gamma_poles
        (e := (x.mul y.inverse).exponent)
        (by simp [RealCharacterData.mul, RealCharacterData.inverse, hx, hy])
        (x.mul y.inverse).parity.val (by simpa [realDiscreteParameter] using hz) n
      rw [realPairLFactor, realLFactor_regular_iff]
      simpa [realPairBlocks, dualBlock, RealBlock.tensor] using fun n => h n
    | induced y =>
      have hy : y.exponent.re = 0 := hy.1
      have h n := avoid_complex_gamma_poles (e := (y.inverse.twistReal x).exponent)
        (a := 0) (b := y.weight) (k := (y.inverse.twistReal x).weight)
        (by simp [ComplexCharacterData.inverse, ComplexCharacterData.twistReal, hx, hy])
        ⟨0, by simp [ComplexCharacterData.inverse, ComplexCharacterData.twistReal]⟩
        (by simpa [realDiscreteParameter] using hz) n
      rw [realPairLFactor, realLFactor_regular_iff]
      simpa [realPairBlocks, dualBlock, RealBlock.tensor] using fun n => h n
  | induced x =>
    have hx : x.exponent.re = 0 := hx.1
    cases y with
    | character y =>
      have hy : y.exponent.re = 0 := hy.1
      have h n := avoid_complex_gamma_poles (e := (x.twistReal y.inverse).exponent)
        (a := x.weight) (b := 0) (k := (x.twistReal y.inverse).weight)
        (by simp [RealCharacterData.inverse, ComplexCharacterData.twistReal, hx, hy])
        ⟨x.weight, by simp [ComplexCharacterData.twistReal]; omega⟩
        (by simpa [realDiscreteParameter] using hz) n
      rw [realPairLFactor, realLFactor_regular_iff]
      simpa [realPairBlocks, dualBlock, RealBlock.tensor] using fun n => h n
    | induced y =>
      have hy : y.exponent.re = 0 := hy.1
      have h₁ n := avoid_complex_gamma_poles (e := (x.mul y.inverse).exponent)
        (a := x.weight) (b := y.weight) (k := (x.mul y.inverse).weight)
        (by simp [ComplexCharacterData.mul, ComplexCharacterData.inverse, hx, hy])
        ⟨x.weight, by simp [ComplexCharacterData.mul, ComplexCharacterData.inverse]; omega⟩
        hz n
      have h₂ n := avoid_complex_gamma_poles (e := (x.mul y.inverse.conj).exponent)
        (a := x.weight) (b := y.weight) (k := (x.mul y.inverse.conj).weight)
        (by simp [ComplexCharacterData.mul, ComplexCharacterData.inverse,
          ComplexCharacterData.conj, hx, hy])
        ⟨x.weight + y.weight, by
          simp [ComplexCharacterData.mul, ComplexCharacterData.inverse,
            ComplexCharacterData.conj]; omega⟩ hz n
      rw [realPairLFactor, realLFactor_regular_iff]
      constructor
      · intro d hd
        simp [realPairBlocks, dualBlock, RealBlock.tensor] at hd
      · intro d hd n
        rcases (by simpa [realPairBlocks, dualBlock, RealBlock.tensor] using hd :
          d = x.mul y.inverse ∨ d = x.mul y.inverse.conj) with rfl | rfl
        · exact h₁ n
        · exact h₂ n

/-- The complex pair L-factor has no pole off the lattice attached to the two discrete
parameters, including negative angular weights. -/
theorem complexDiscretePair_denominator_ne_zero (x y : ComplexCharacterData) (z : ℂ)
    (hx : complexParameterSystem.IsDiscrete x) (hy : complexParameterSystem.IsDiscrete y)
    (hz : ∀ l : ℤ, z.re - (complexParameterSystem.discreteParameter x +
      complexParameterSystem.discreteParameter y) ≠ l) :
    (complexPairLFactor [x] [y.inverse]).denominator z ≠ 0 := by
  change x.exponent.re = 0 at hx
  change y.exponent.re = 0 at hy
  have h n := avoid_complex_gamma_poles (e := (x.mul y.inverse).exponent)
    (a := x.weight) (b := y.weight) (k := (x.mul y.inverse).weight)
    (by simp [ComplexCharacterData.mul, ComplexCharacterData.inverse, hx, hy])
    ⟨x.weight, by simp [ComplexCharacterData.mul, ComplexCharacterData.inverse]; omega⟩ hz n
  rw [complexPairLFactor, complexLFactor_regular_iff]
  simpa [complexPairBlocks] using fun n => h n

private theorem outside_pair_lattice_add_one {x u : ℝ} (h : ∀ l : ℤ, x - u ≠ l) :
    ∀ l : ℤ, 1 + x - u ≠ l := by
  intro l hl
  apply h (l - 1)
  push_cast
  linarith

section DiscretePairs

variable {σ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ} {t : Fin B.length → ℝ}

/-- The real normalizing numerator is nonzero at every point satisfying the lattice condition
for all inversions and the specified real discrete parameters. -/
theorem real_normalizingNumerator_ne_zero {d : Fin B.length → RealBlock}
    (hD : ∀ i, realParameterSystem.IsDiscrete (d i))
    (ht : ∀ i, realDiscreteParameter (d i) = t i)
    (hs : ∀ i j : Fin B.length, i < j → ∀ l : ℤ, (s i - s j).re - (t i + t j) ≠ l) :
    normalizingNumerator realParameterSystem σ (fun i => [d i]) s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  have hij' := ((mem_permutationInversions_iff _ _ _).mp hij).1
  apply realDiscretePair_denominator_ne_zero _ _ _ (hD _) (hD _)
  rw [ht, ht, show 1 + s ij.1 - s ij.2 = 1 + (s ij.1 - s ij.2) by ring,
    Complex.add_re, Complex.one_re]
  exact outside_pair_lattice_add_one (hs _ _ hij')

/-- The complex normalizing numerator is nonzero at every point satisfying the lattice
condition for all inversions and the specified complex discrete parameters. -/
theorem complex_normalizingNumerator_ne_zero {d : Fin B.length → ComplexCharacterData}
    (hD : ∀ i, complexParameterSystem.IsDiscrete (d i))
    (ht : ∀ i, complexParameterSystem.discreteParameter (d i) = t i)
    (hs : ∀ i j : Fin B.length, i < j → ∀ l : ℤ, (s i - s j).re - (t i + t j) ≠ l) :
    normalizingNumerator complexParameterSystem σ (fun i => [d i]) s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  have hij' := ((mem_permutationInversions_iff _ _ _).mp hij).1
  apply complexDiscretePair_denominator_ne_zero _ _ _ (hD _) (hD _)
  rw [ht, ht, show 1 + s ij.1 - s ij.2 = 1 + (s ij.1 - s ij.2) by ring,
    Complex.add_re, Complex.one_re]
  exact outside_pair_lattice_add_one (hs _ _ hij')

/-- For real discrete blocks the scalar normalization preserves regularity at any point
satisfying the lattice condition. -/
theorem real_discretePair_of_unnormalized {a : ℝˣ} {δ : Blocks ℝ B}
    (hδ : ∀ i, IsDiscreteSeriesBlock realParameterSystem (δ i) (t i))
    (hs : ∀ i j : Fin B.length, i < j → ∀ l : ℤ, (s i - s j).re - (t i + t j) ≠ l)
    (h : IsHolomorphicAt (IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a)
      σ δ) s) : IsNormalizedHolomorphicAt realParameterSystem a σ δ s := by
  choose d hp hd ht using hδ
  obtain ⟨P₀, hP₀, hreg⟩ := h
  exact normalizedHolomorphicAt_of_unnormalized (ds := fun i => [d i]) hp hP₀
    (fun xs ys => differentiable_realEpsilon _ _ _ _) hreg (real_normalizingNumerator_ne_zero hd ht hs)

/-- For complex discrete blocks the scalar normalization preserves regularity at any point
satisfying the lattice condition. -/
theorem complex_discretePair_of_unnormalized {a : ℂˣ} {δ : Blocks ℂ B}
    (hδ : ∀ i, IsDiscreteSeriesBlock complexParameterSystem (δ i) (t i))
    (hs : ∀ i j : Fin B.length, i < j → ∀ l : ℤ, (s i - s j).re - (t i + t j) ≠ l)
    (h : IsHolomorphicAt (IsUnnormalizedPresentation (complexParameterSystem.selfDualMeasure a)
      σ δ) s) : IsNormalizedHolomorphicAt complexParameterSystem a σ δ s := by
  choose d hp hd ht using hδ
  obtain ⟨P₀, hP₀, hreg⟩ := h
  exact normalizedHolomorphicAt_of_unnormalized (ds := fun i => [d i]) hp hP₀
    (fun xs ys => differentiable_complexEpsilon _ _ _ _) hreg (complex_normalizingNumerator_ne_zero hd ht hs)

end DiscretePairs

end Langlands.NormalizedIntertwining.Archimedean
