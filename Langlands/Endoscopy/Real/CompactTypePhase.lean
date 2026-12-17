import Langlands.Endoscopy.Real.ComplexJacquetIntegral

/-!
# The spectral phase on the minimal type

For strictly decreasing angular weights `m`, the Whittaker-normalized twisted intertwiner `T`
of the angular principal series of `GL_{n+1}(ℂ)` is normalized by the Jacquet functional.
The operator `π(J⁻¹)T` then acts on the minimal type by `(-i)^{∑_{i<j}(mᵢ - mⱼ)}`. This file
states that result, together with:

* its rank one case;
* its factorization along the reduced expression `(s₀)(s₁s₀)⋯(s_{n-1}⋯s₀)` of the longest
  element.

It proves that the rank one case and the factorization imply the general formula. It also
proves that the scalar is the ratio `ℓ(f₀)/ℓ(π(J) f₀)` of Jacquet functionals whenever the
denominator is nonzero.
-/

noncomputable section

namespace Langlands.Endoscopy.Real

open Langlands.Archimedean Langlands.Endoscopy Whittaker

/-! ## The scalar and its targets -/

/-- `π(J⁻¹)T` acts by `c` on the minimal type. This holds for every Jacquet-normalized
twisted intertwiner `T` and every minimal type vector. -/
def CompactTypeScalarIs (n : ℕ) (m : Fin (n + 1) → ℤ) (c : ℂ) : Prop :=
  ∀ ℓ : glFunctionals psiC n (angularRepresentation (n + 1) m), IsJacquetFunctional ℓ →
    ∀ T : WhittakerTwist (complexTwist (n + 1)) (angularRepresentation (n + 1) m) ℓ,
    ∀ f₀ : Langlands.GeneralLinear (n + 1) ℂ → ℂ, IsMinimalTypeVector m f₀ →
      ActsOnMinimalTypeBy (T.op : angularPrincipalSeries (n + 1) m →ₗ[ℂ] _) f₀ c

/-- The spectral phase. For strictly decreasing angular weights, `π(J⁻¹)T` acts on the
minimal type by `(-i)^{∑_{i<j}(mᵢ - mⱼ)}`. -/
def CompactTypePhaseStatement : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 1) → ℤ), StrictAnti m → CompactTypeScalarIs n m (spectralPhase m)

/-- The rank one evaluation. For the angular weights `(a, b)` with `a > b`, `π(J⁻¹)T` acts on
the minimal type of `GL₂(ℂ)` by `(-i)^{a-b}`. -/
def RankOnePhaseStatement : Prop :=
  ∀ a b : ℤ, b < a → CompactTypeScalarIs 1 ![a, b] ((-Complex.I) ^ (a - b))

/-! ## A reduced expression of the longest element -/

/-- The letters `j, j - 1, …, 0`, that is, the word `s_j s_{j-1} ⋯ s₀`. -/
def cycleLetters : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (j + 1) :: cycleLetters j

/-- The reduced expression `(s₀)(s₁s₀)(s₂s₁s₀)⋯(s_{k-1}⋯s₀)` of the longest element of
`S_{k+1}`. The letter `i` stands for the simple reflection `sᵢ = (i i+1)`. -/
def longWord : ℕ → List ℕ
  | 0 => []
  | k + 1 => longWord k ++ cycleLetters k

/-- The pairs of positions compared along a word, read from the permutation `σ`. The letter
`i` read after a prefix with product `σ` compares the positions `σ i < σ (i+1)`. These are
the positive roots `σ(αᵢ)` inverted along the word. -/
def wordPairsFrom : (ℕ → ℕ) → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | σ, i :: w => (σ i, σ (i + 1)) :: wordPairsFrom (σ ∘ Equiv.swap i (i + 1)) w

/-- The product of a word, composed onto `σ`. -/
def wordPerm : (ℕ → ℕ) → List ℕ → (ℕ → ℕ)
  | σ, [] => σ
  | σ, i :: w => wordPerm (σ ∘ Equiv.swap i (i + 1)) w

/-- The weights extended by `0` beyond the last position. -/
def extendWeights {N : ℕ} (m : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : k < N then m ⟨k, h⟩ else 0

/-- Factorization along the reduced expression. Suppose `c₂ a b` is the rank one scalar for
the weights `(a, b)`. Then the scalar of `GL_{n+1}(ℂ)` is the product of the rank one scalars
of the weight pairs met along `longWord n`. -/
def PhaseFactorizationStatement : Prop :=
  ∀ c₂ : ℤ → ℤ → ℂ, (∀ a b : ℤ, b < a → CompactTypeScalarIs 1 ![a, b] (c₂ a b)) →
    ∀ (n : ℕ) (m : Fin (n + 1) → ℤ), StrictAnti m →
      CompactTypeScalarIs n m ((wordPairsFrom id (longWord n)).map
        fun p => c₂ (extendWeights m p.1) (extendWeights m p.2)).prod

theorem wordPairsFrom_append (σ : ℕ → ℕ) (w w' : List ℕ) :
    wordPairsFrom σ (w ++ w') = wordPairsFrom σ w ++ wordPairsFrom (wordPerm σ w) w' := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih => simp [wordPairsFrom, wordPerm, ih]

theorem wordPerm_append (σ : ℕ → ℕ) (w w' : List ℕ) :
    wordPerm σ (w ++ w') = wordPerm (wordPerm σ w) w' := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih => simp [wordPerm, ih]

theorem wordPairsFrom_cycleLetters (σ : ℕ → ℕ) (j : ℕ) :
    wordPairsFrom σ (cycleLetters j) =
      (List.range (j + 1)).reverse.map fun i => (σ i, σ (j + 1)) := by
  induction j generalizing σ with
  | zero => rfl
  | succ j ih =>
    rw [cycleLetters, wordPairsFrom, ih]
    conv_rhs => rw [List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append,
      Function.comp_apply, Equiv.swap_apply_left]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_reverse, List.mem_range] at hi
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem wordPerm_cycleLetters (σ : ℕ → ℕ) (j : ℕ) :
    wordPerm σ (cycleLetters j) =
      fun p => if p = 0 then σ (j + 1) else if p ≤ j + 1 then σ (p - 1) else σ p := by
  induction j generalizing σ with
  | zero =>
    funext p
    simp only [cycleLetters, wordPerm, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (congr 1; omega)
  | succ j ih =>
    rw [cycleLetters, wordPerm, ih]
    funext p
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (congr 1; omega)

/-- The word `longWord k` has product the reversal of `0, …, k`. -/
theorem wordPerm_longWord (k : ℕ) :
    wordPerm id (longWord k) = fun p => if p ≤ k then k - p else p := by
  induction k with
  | zero =>
    funext p
    simp only [longWord, wordPerm, id]
    split_ifs <;> omega
  | succ k ih =>
    rw [longWord, wordPerm_append, ih, wordPerm_cycleLetters]
    funext p
    split_ifs <;> omega

/-- Along `longWord k` the pairs met are `(b - i, b + 1)` for `b < k` and `i ≤ b`: every pair
`a < b ≤ k` exactly once. -/
theorem wordPairs_longWord (k : ℕ) :
    wordPairsFrom id (longWord k) = (List.range k).flatMap
      fun b => (List.range (b + 1)).reverse.map fun i => (b - i, b + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [longWord, wordPairsFrom_append, ih, wordPerm_longWord, wordPairsFrom_cycleLetters]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_reverse, List.mem_range] at hi
    have h1 : i ≤ k := by omega
    have h2 : ¬ (k + 1 ≤ k) := by omega
    simp [h1, h2]

/-! ## The general phase from rank one and the factorization -/

private theorem list_prod_zpow {α : Type*} (l : List α) (e : α → ℤ) {x : ℂ} (hx : x ≠ 0) :
    (l.map fun p => x ^ e p).prod = x ^ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      zpow_add₀ hx]

private theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The exponent along `longWord k`, as a sum over the blocks. -/
private theorem longWord_exponent (w : ℕ → ℤ) (k : ℕ) :
    ((wordPairsFrom id (longWord k)).map fun p => w p.1 - w p.2).sum =
      ∑ i ∈ Finset.range (k + 1), ((k : ℤ) - 2 * i) * w i := by
  rw [wordPairs_longWord]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, ih, List.map_map, List.map_reverse, List.sum_reverse]
    have hblock : ((List.range (k + 1)).map
        ((fun p : ℕ × ℕ => w p.1 - w p.2) ∘ fun i => (k - i, k + 1))).sum =
        ∑ i ∈ Finset.range (k + 1), (w i - w (k + 1)) := by
      rw [list_sum_range (fun i => ((fun p : ℕ × ℕ => w p.1 - w p.2) ∘ fun i => (k - i, k + 1)) i)]
      simp only [Function.comp_apply]
      rw [← Finset.sum_range_reflect (fun i => w i - w (k + 1)) (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      congr 2
    rw [hblock, Finset.sum_range_succ _ (k + 1), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hsplit : ∑ i ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℤ) - 2 * i) * w i =
        ∑ i ∈ Finset.range (k + 1), ((k : ℤ) - 2 * i) * w i +
          ∑ i ∈ Finset.range (k + 1), w i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hsplit]
    push_cast
    ring

theorem phaseExponent_eq_longWord {n : ℕ} (m : Fin (n + 1) → ℤ) :
    phaseExponent m = ((wordPairsFrom id (longWord n)).map
      fun p => extendWeights m p.1 - extendWeights m p.2).sum := by
  rw [longWord_exponent, phaseExponent_eq, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : extendWeights m i = m i := by simp [extendWeights, i.isLt]
  rw [hi]
  push_cast
  ring

/-- The product of the rank one phases along `longWord n` is the spectral phase. -/
theorem longWord_phase_prod {n : ℕ} (m : Fin (n + 1) → ℤ) :
    ((wordPairsFrom id (longWord n)).map
      fun p => (-Complex.I) ^ (extendWeights m p.1 - extendWeights m p.2)).prod =
      spectralPhase m := by
  rw [spectralPhase, phaseExponent_eq_longWord]
  exact list_prod_zpow _ (fun p : ℕ × ℕ => extendWeights m p.1 - extendWeights m p.2)
    (neg_ne_zero.mpr Complex.I_ne_zero)

/-- The rank one evaluation and the factorization along `longWord n` give the spectral
phase. -/
theorem compactTypePhase_of_factorization (hfac : PhaseFactorizationStatement)
    (hone : RankOnePhaseStatement) : CompactTypePhaseStatement := by
  intro n m hm
  have h := hfac (fun a b => (-Complex.I) ^ (a - b)) hone n m hm
  rwa [longWord_phase_prod] at h

/-! ## The scalar as a ratio of Jacquet functionals -/

/-- The ratio `ℓ(f₀)/ℓ(π(J) f₀)` of Jacquet functionals. -/
def jacquetRatio {n : ℕ} (f₀ : Langlands.GeneralLinear (n + 1) ℂ → ℂ) : ℂ :=
  jacquetFunctional psiC f₀ / jacquetFunctional psiC (rightTranslate (signedJ (n + 1)) f₀)

/-- If the Jacquet functional does not vanish at `π(J) f₀`, the scalar of `π(J⁻¹)T` on the
minimal type is the ratio `ℓ(f₀)/ℓ(π(J) f₀)`. -/
theorem scalar_eq_jacquetRatio {n : ℕ} {m : Fin (n + 1) → ℤ}
    {ℓ : glFunctionals psiC n (angularRepresentation (n + 1) m)} (hℓ : IsJacquetFunctional ℓ)
    (T : WhittakerTwist (complexTwist (n + 1)) (angularRepresentation (n + 1) m) ℓ)
    {f₀ : Langlands.GeneralLinear (n + 1) ℂ → ℂ} (hf₀ : IsMinimalTypeVector m f₀) {c : ℂ}
    (hc : ActsOnMinimalTypeBy (T.op : angularPrincipalSeries (n + 1) m →ₗ[ℂ] _) f₀ c)
    (hne : jacquetFunctional psiC (rightTranslate (signedJ (n + 1)) f₀) ≠ 0) :
    c = jacquetRatio f₀ := by
  have h := whittaker_eq_scalar_mul (v := ⟨f₀, hf₀.1⟩) T hc (self_mem_minimalType f₀)
  rw [hℓ, hℓ] at h
  rw [jacquetRatio, eq_div_iff hne]
  exact h.symm

end Langlands.Endoscopy.Real
