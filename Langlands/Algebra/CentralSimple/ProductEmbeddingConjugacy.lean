import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Pi

/-! # Conjugacy and centralizers of product algebra embeddings -/

universe u v

namespace Langlands.CentralSimple.ProductEmbedding

variable {ι : Type u} {R A B : ι → Type v}
  [∀ i, CommSemiring (R i)] [∀ i, Semiring (A i)] [∀ i, Semiring (B i)]
  [∀ i, Algebra (R i) (A i)] [∀ i, Algebra (R i) (B i)]

variable [DecidableEq ι]

private theorem algebraMap_single {C : ι → Type v} [∀ i, Semiring (C i)]
    [∀ i, Algebra (R i) (C i)] (i : ι) (r : R i) :
    (fun j => algebraMap (R j) (C j) (Pi.single i r j)) =
      Pi.single i (algebraMap (R i) (C i) r) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

variable (f : (∀ i, A i) →+* (∀ i, B i))
  (hf : ∀ r : ∀ i, R i, f (fun i => algebraMap (R i) (A i) (r i)) =
    fun i => algebraMap (R i) (B i) (r i))

include hf

private theorem map_single_algebraMap (i : ι) (r : R i) :
    f (Pi.single i (algebraMap (R i) (A i) r)) =
      Pi.single i (algebraMap (R i) (B i) r) := by
  rw [← algebraMap_single, hf, algebraMap_single]

private theorem map_single_one (i : ι) :
    f (Pi.single i (1 : A i)) = Pi.single i (1 : B i) := by
  simpa only [map_one] using map_single_algebraMap f hf i (1 : R i)

/-- Restrict a product homomorphism that preserves the component scalars to one factor. -/
def component (i : ι) : A i →ₐ[R i] B i where
  toFun a := f (Pi.single i a) i
  map_one' := by rw [map_single_one f hf, Pi.single_eq_same]
  map_zero' := by rw [Pi.single_zero, map_zero, Pi.zero_apply]
  map_add' a b := by rw [Pi.single_add, map_add, Pi.add_apply]
  map_mul' a b := by rw [Pi.single_mul, map_mul, Pi.mul_apply]
  commutes' r := by rw [map_single_algebraMap f hf, Pi.single_eq_same]

/-- Evaluating the product map is the corresponding factor map on that coordinate. -/
theorem apply_eq_component (a : ∀ i, A i) (i : ι) : f a i = component f hf i (a i) := by
  have h := congrFun (map_mul f a (Pi.single i (1 : A i))) i
  rw [← Pi.single_mul_right, mul_one, map_single_one f hf] at h
  change f a i = f (Pi.single i (a i)) i
  simpa only [Pi.mul_apply, Pi.single_eq_same, mul_one] using h.symm

/-- Injectivity of the product map reflects to each factor. -/
theorem component_injective (h : Function.Injective f) (i : ι) :
    Function.Injective (component f hf i) := by
  intro a b hab
  have he : f (Pi.single i a) = f (Pi.single i b) := by
    funext j
    rw [apply_eq_component f hf, apply_eq_component f hf]
    by_cases hj : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hab
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
  exact (Pi.single_injective i) (h he)

/-- Factorwise unit conjugacies and self-centralizer conditions combine into the same
assertions for the scalar-preserving product embeddings. -/
theorem conjugacy_and_selfCentralizer
    (g : (∀ i, A i) →+* (∀ i, B i))
    (hg : ∀ r : ∀ i, R i, g (fun i => algebraMap (R i) (A i) (r i)) =
      fun i => algebraMap (R i) (B i) (r i))
    (hinjf : Function.Injective f) (hinjg : Function.Injective g)
    (hfactor : ∀ i (a b : A i →ₐ[R i] B i), Function.Injective a → Function.Injective b →
      (∃ u : (B i)ˣ, ∀ y, b y = u * a y * ↑u⁻¹) ∧
        ∀ x, (∀ y, x * a y = a y * x) → ∃ y, a y = x) :
    (∃ u : (∀ i, B i)ˣ, ∀ y, g y = u * f y * ↑u⁻¹) ∧
      ∀ x, (∀ y, x * f y = f y * x) → ∃ y, f y = x := by
  classical
  have h (i : ι) := hfactor i (component f hf i) (component g hg i)
    (component_injective f hf hinjf i) (component_injective g hg hinjg i)
  choose w hw using fun i => (h i).1
  let u := (MulEquiv.piUnits : (∀ i, B i)ˣ ≃* (∀ i, (B i)ˣ)).symm w
  constructor
  · refine ⟨u, fun y => funext fun i => ?_⟩
    change g y i = (w i : B i) * f y i * ↑(w i)⁻¹
    rw [apply_eq_component g hg, apply_eq_component f hf]
    exact hw i (y i)
  · intro x hx
    have hy (i : ι) : ∃ y : A i, component f hf i y = x i := by
      apply (h i).2 (x i)
      intro y
      have hxy := congrFun (hx (Pi.single i y)) i
      simpa only [Pi.mul_apply, apply_eq_component f hf (Pi.single i y) i,
        Pi.single_eq_same] using hxy
    choose y hy using hy
    exact ⟨y, funext fun i => (apply_eq_component f hf y i).trans (hy i)⟩

end Langlands.CentralSimple.ProductEmbedding
