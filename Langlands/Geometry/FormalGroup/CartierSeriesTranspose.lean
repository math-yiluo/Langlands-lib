import Langlands.Geometry.FormalGroup.CartierFiniteExpansion
import Langlands.Geometry.FormalGroup.CartierSeriesNormComparison
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Transposition of Cartier series expansions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open WittCovector Diagonal
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]

private theorem coeff_constant_mul {R : Type*} [CommRing R] (x : R) (y : C p R) (q : ℚ) :
    coeff (algebraMap R (C p R) x * y) q = x * coeff y q := by
  rcases lt_or_ge q p with h|h
  · rw [coeff_mul _ _ h, finsum_eq_single _ 0, coeff_algebraMap, ite_eq_left rfl, sub_zero]
    intro t ht
    rw [coeff_algebraMap, ite_eq_right ht, zero_mul]
  rw [coeff_of_ge _ h, coeff_of_ge _ h, mul_zero]

variable (p k)
local notation "B" => C p k ⊗[k] C p k
local notation "D" => C p (C p k)
local notation "swap" => Algebra.TensorProduct.comm k (C p k) (C p k)

/-- Regard the left factor as coefficients and the right factor as the outer variable. -/
def nest : B →ₐ[C p k] D := by
  letI : Algebra k D := ((constant p (C p k)).comp (constant p k)).toAlgebra
  letI : IsScalarTower k (C p k) D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : C p k →ₐ[k] D :=
    { map p (algebraMap k (C p k)) with
      commutes' := by
        intro r
        change map p _ (algebraMap k (C p k) r) = algebraMap (C p k) D (algebraMap k (C p k) r)
        apply ext
        intro q
        rw [coeff_map, coeff_algebraMap, coeff_algebraMap]
        split <;> simp }
  exact Algebra.TensorProduct.lift (Algebra.ofId _ _) f (fun _ _ => Commute.all _ _)

theorem nest_tmul (x y : C p k) : nest p k (x ⊗ₜ[k] y) =
    algebraMap (C p k) D x * map p (algebraMap k (C p k)) y := rfl

theorem coeff_nest_tmul (x y : C p k) (q : ℚ) :
    coeff (nest p k (x ⊗ₜ[k] y)) q = x * algebraMap k (C p k) (coeff y q) := by
  rw [nest_tmul, coeff_constant_mul, coeff_map]

theorem coeff_nest_swap (z : B) (q t : ℚ) :
    coeff (coeff (nest p k (swap z)) q) t = coeff (coeff (nest p k z) t) q := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.comm_tmul, coeff_nest_tmul, coeff_nest_tmul,
      mul_comm y, mul_comm x, coeff_constant_mul, coeff_constant_mul, mul_comm]
  | add z w hz hw => simp only [map_add, coeff_add, hz, hw]

theorem nest_swap_eq {z w : B} (h : nest p k z = nest p k w) :
    nest p k (swap z) = nest p k (swap w) := by
  apply ext
  intro q
  apply ext
  intro t
  rw [coeff_nest_swap, coeff_nest_swap, h]

private theorem nest_term (i j : ℕ) (a : k) : nest p k (term p i a ⊗ₜ[k] term p j 1) =
    monomial _ (exponent_allowed p j) (term p i a) := by
  apply ext
  intro q
  rw [coeff_nest_tmul, coeff_term, coeff_monomial]
  by_cases h : q = exponent p j
  · simp [h, exponent_lt]
  simp [h]

private theorem swap_term (i j : ℕ) (a : k) : swap (term p i a ⊗ₜ[k] term p j 1) =
    term p j a ⊗ₜ[k] term p i 1 := by
  rw [Algebra.TensorProduct.comm_tmul, term_factor p i a, term_factor p j a,
    mul_comm _ (algebraMap k _ a), mul_comm _ (algebraMap k _ a),
    ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

variable [CharP k p]

private def tensorFactor (i j : ℕ) (a : k) : B :=
  ArtinHasse.value ((algebraMap (C p k) B).comp (reduce p (C p k)))
    (term p i a ⊗ₜ[k] term p j 1)

omit [CharP k p] in
private theorem tensor_nil (i j : ℕ) (a : k) :
    IsNilpotent (term p i a ⊗ₜ[k] term p j (1 : k)) := by
  obtain ⟨n, hn⟩ := term_nilpotent p i a
  exact ⟨n, by rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.zero_tmul]⟩

private theorem nest_tensorFactor (i j : ℕ) (a : k) :
    nest p k (tensorFactor p k i j a) = ahFactor p j (term p i a) := by
  change (nest p k).toRingHom _ = _
  rw [tensorFactor, ArtinHasse.map_value _ _ (tensor_nil p k i j a), ← RingHom.comp_assoc,
    comp_reduce]
  change ArtinHasse.value _ (nest p k _) = _
  rw [nest_term]
  rfl

private theorem nest_swap_tensorFactor (i j : ℕ) (a : k) :
    nest p k (swap (tensorFactor p k i j a)) = ahFactor p i (term p j a) := by
  change ((nest p k).toRingHom.comp (swap).toRingHom) (tensorFactor p k i j a) = _
  rw [tensorFactor, ArtinHasse.map_value _ _ (tensor_nil p k i j a), ← RingHom.comp_assoc,
    comp_reduce, RingHom.comp_apply]
  change ArtinHasse.value _ (nest p k (swap _)) = _
  rw [swap_term, nest_term]
  rfl

/-- A product of Artin–Hasse factors on a square of fractional monomials. -/
def squareProduct (a : ℕ → ℕ → k) (n : ℕ) : B :=
  ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range n, tensorFactor p k i j (a i j)

private theorem nest_squareProduct (a : ℕ → ℕ → k) (n : ℕ) :
    nest p k (squareProduct p k a n) =
      ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range n, ahFactor p j (term p i (a i j)) := by
  simp only [squareProduct, map_prod, nest_tensorFactor]

theorem nest_swap_squareProduct (a : ℕ → ℕ → k) (n : ℕ) :
    nest p k (swap (squareProduct p k a n)) = nest p k (squareProduct p k (flip a) n) := by
  rw [nest_squareProduct]
  simp only [squareProduct, map_prod, nest_swap_tensorFactor, flip]
  rw [Finset.prod_comm]

theorem squareProduct_normOne (a : ℕ → ℕ → k) (n : ℕ) : NormOne k (nest p k (squareProduct p k a n)) := by
  rw [nest_squareProduct]
  exact NormOne.prod _ _ fun _ => NormOne.prod _ _ fun _ => normOne_ahFactor p k _ _

theorem squareProduct_projectable (a : ℕ → ℕ → k) (n : ℕ) :
    Projectable (nest p k (squareProduct p k a n)) := by
  rw [nest_squareProduct]
  exact Projectable.prod _ _ fun _ => Projectable.prod _ _ fun _ => ahFactor_projectable p _ _

theorem project_squareProduct (a : ℕ → ℕ → k) (n : ℕ) :
    (squareProduct_projectable p k a n).project = squareSum p a n := by
  generalize_proofs _ _ h
  revert h
  rw [nest_squareProduct]
  intro h
  rw [Projectable.project_prod _ _ (fun j => Projectable.prod _ _
    fun i => ahFactor_projectable p j (term p i (a i j)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Projectable.project_prod _ _ (fun i => ahFactor_projectable p j (term p i (a i j)))]
  exact Finset.sum_congr rfl fun _ _ => project_ahFactor _ _ _

variable [PerfectRing k p] [IsAlgClosed k]

/-- The projections in opposite orders have transposed finite expansions. -/
theorem transpose_of_expansions (z : B) (hz : NormOne k (nest p k z))
    (px : Projectable (nest p k z)) (py : Projectable (nest p k (swap z)))
    {a b : ℕ → ℕ → k} {n : ℕ} (ha : InSquare a n) (hb : InSquare b n)
    (ex : Expands p a px.project) (ey : Expands p b py.project) : b = flip a := by
  have he : nest p k z = nest p k (squareProduct p k a n) := by
    apply hz.eq_of_project_eq (squareProduct_normOne p k a n) px (squareProduct_projectable p k a n)
    rw [project_squareProduct, ex.eq_squareSum p ha]
  have he' := nest_swap_eq p k he
  rw [nest_swap_squareProduct] at he'
  apply squareSum_injective p hb (fun i j h => ha j i h.symm)
  rw [← ey.eq_squareSum p hb, ← project_squareProduct]
  clear ey
  revert py
  rw [he']
  exact fun _ => rfl

end Langlands.DieudonneCovectors.CartierSeries
