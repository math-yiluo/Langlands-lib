import Langlands.Endoscopy.GenericIntertwining.ClassicalMaximal
import Langlands.Endoscopy.GenericIntertwining.SignedProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Specialization on signed inversion sets -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct SignedPermutation Filter
open scoped Topology

/-- Direct factors indexed by signed blocks. At a negative index the
block parameter is the conjugate dual of the positive one. -/
structure ClassicalTable (m : ℕ) where
  pair : Index m → Index m → RegularL
  tensor : Index m → RegularL
  second : Index m → RegularL
  pairEps : Index m → Index m → SpectralEpsilon
  tensorEps : Fin m → SpectralEpsilon
  secondEps : Fin m → SpectralEpsilon
  rank : Fin m → ℕ
  n₀ : ℕ
  extension : ℂˣ
  weyl : Fin m → ℂˣ

namespace ClassicalTable

variable {m : ℕ} (T : ClassicalTable m)

/-- For a pair, duality exchanges its two signed indices. -/
def exchange (i j : Index m) : GradedFactor :=
  ⟨T.pair i j, T.pair j i, T.pairEps i j⟩

/-- The two dual factors are read from the negative block. This uses
the convention of simultaneous field conjugation on the spectral data. -/
def maximal (i : Fin m) : ClassicalMaximal where
  tensor := ⟨T.tensor (i, false), T.tensor (i, true), T.tensorEps i⟩
  second := ⟨T.second (i, false), T.second (i, true), T.secondEps i⟩
  k := T.rank i
  n₀ := T.n₀
  extension := T.extension
  weyl := T.weyl i

def W (i j : Index m) : ℂˣ := (T.pair i j).value

def D (i : Index m) : ℂˣ := (T.tensor i).value * (T.second i).value

theorem maximal_ratio (i : Fin m) :
    (T.maximal i).ratio = T.D (i, true) / T.D (i, false) := div_mul_div_comm ..

/-- The second summand accounts for a whole maximal classical step,
including both grades when present. -/
abbrev Root (m : ℕ) := (↥(pairs m) × Bool) ⊕ Fin m

def inversions (w : SignedPermutation m) : Finset (Root m) :=
  (((pairs m).attach ×ˢ Finset.univ).filter fun q => w.inverted q.1.val.1 q.1.val.2 q.2).disjSum
    (Finset.univ.filter fun i => w.neg i)

/-- A line in the open positive chamber. -/
structure Direction (m : ℕ) where
  val : Fin m → ℂ
  decreasing : StrictAnti fun i => (val i).re
  positive : ∀ i, 0 < (val i).re

variable (d : Direction m)

def Direction.slope (p : ↥(pairs m)) (b : Bool) : ℂ :=
  d.val p.val.1 - if b then -d.val p.val.2 else d.val p.val.2

theorem Direction.slope_pos (p : ↥(pairs m)) (b : Bool) : 0 < (d.slope p b).re := by
  cases b
  · simpa [slope] using sub_pos.mpr (d.decreasing (mem_pairs.mp p.property))
  · simpa [slope] using add_pos (d.positive p.val.1) (d.positive p.val.2)

theorem Direction.slope_ne (p : ↥(pairs m)) (b : Bool) : d.slope p b ≠ 0 := by
  intro h
  exact (d.slope_pos p b).ne (by rw [h, Complex.zero_re])

theorem Direction.ne (i : Fin m) : d.val i ≠ 0 := by
  intro h
  exact (d.positive i).ne (by rw [h, Complex.zero_re])

def step : Root m → SpectralStep
  | .inl (p, b) => (T.exchange (p.val.1, false) (p.val.2, b)).step 1 1
      (d.slope p b) (d.slope_ne p b)
  | .inr i => (T.maximal i).step (d.val i) (d.ne i)

def weight : Root m → ℂˣ
  | .inl (p, b) => T.W (p.val.2, b) (p.val.1, false) / T.W (p.val.1, false) (p.val.2, b)
  | .inr i => T.D (i, true) / T.D (i, false)

theorem ratio_step (a : Root m) : (T.step d a).ratio = (T.weight a : ℂ) := by
  rcases a with ⟨p,b⟩ | i
  · exact GradedFactor.ratio_step ..
  · rw [step, ClassicalMaximal.ratio_step, maximal_ratio, weight]

theorem prod_weight (w : SignedPermutation m) :
    ∏ a ∈ inversions w, T.weight a = w.pairProduct T.W * w.singleProduct T.D := by
  rw [inversions, Finset.prod_disjSum, Finset.prod_filter, Finset.prod_product,
    Finset.prod_filter, pairProduct, singleProduct, ← Finset.prod_attach (pairs m)]
  rfl

/-- Multiplication of all maximal steps in any enumeration of the inversions. -/
def product (l : List (Root m)) : SpectralStep := SpectralStep.product (l.map (T.step d))

theorem ratio_product (w : SignedPermutation m) (l : List (Root m))
    (hl : l.Nodup) (he : l.toFinset = inversions w) :
    (T.product d l).ratio = (↑(w.pairProduct T.W * w.singleProduct T.D) : ℂ) := by
  rw [product, SpectralStep.ratio_product, List.map_map, ← T.prod_weight w]
  simp only [Function.comp_def, ratio_step, ← List.prod_toFinset _ hl, he]
  exact (map_prod (Units.coeHom ℂ) T.weight (inversions w)).symm

/-- Preservation hypotheses only on regular values at one. -/
structure Stable (w : SignedPermutation m) : Prop where
  pairs : ∀ i j : Index m, i.1 ≠ j.1 → T.W (w.act i) (w.act j) = T.W i j
  dual : ∀ i j, i ≠ j → ∀ a b : Bool, T.W (i, !a) (j, !b) = T.W (j, b) (i, a)
  residual : ∀ i, T.D (w.act i) = T.D i

theorem product_limit {w : SignedPermutation m} (ht : T.Stable w) {l : List (Root m)}
    (hl : l.Nodup) (he : l.toFinset = inversions w) :
    Tendsto ((T.product d l).coefficient * (T.product d l).normalizer) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨hp, hs⟩ := SignedPermutation.stable ht.pairs ht.dual ht.residual
  have h := (T.product d l).product_limit
  rwa [T.ratio_product d w l hl he, hp, hs, mul_one, Units.val_one] at h

end ClassicalTable

end Langlands.Endoscopy.GenericIntertwining
