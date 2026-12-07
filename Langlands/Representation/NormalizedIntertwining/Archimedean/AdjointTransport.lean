import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-!
# Transport along `σ⁻¹(σB) = B` and the conjugated normalizing factors

The operator `N(σ⁻¹, σπ, ·)` lands in the induced representation of the blocks
`σ⁻¹(σπ)` of the shape `σ⁻¹(σB)`, which equals `B` only propositionally. This module compares
slices for the two shapes, and computes the normalizing factors of `σ⁻¹` at `-σt̄` from those
of `σ` at `t` under `UnitaryPairFactorConjugationFor`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Shapes that are equal -/

theorem slice_eq_of_shape_eq {C B : BlockShape N} (hC : C = B) (e : B.Levi F → C.Levi F)
    (he : ∀ m, HEq (e m) m) (s₁ : Fin C.length → ℂ) (s₂ : Fin B.length → ℂ) (hs : HEq s₁ s₂)
    (h : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F) (m : B.Levi F) :
    slice C s₁ h g (e m) = slice B s₂ h g m := by
  subst hC
  have h1 : e m = m := eq_of_heq (he m)
  have h2 : s₁ = s₂ := eq_of_heq hs
  rw [h1, h2]

theorem comp_mem_kFiniteLeviProduct_of_shape_eq {C B : BlockShape N} (hC : C = B)
    (πC : Blocks F C) (πB : Blocks F B) (hπ : HEq πC πB) (e : B.Levi F → C.Levi F)
    (he : ∀ m, HEq (e m) m) (χ : C.Levi F → ℂ) (hχ : χ ∈ kFiniteLeviProduct πC) :
    (fun m => χ (e m)) ∈ kFiniteLeviProduct πB := by
  subst hC
  have h1 : e = id := funext fun m => eq_of_heq (he m)
  have h2 : πC = πB := eq_of_heq hπ
  subst h1 h2
  exact hχ

/-! ### The shape `σ⁻¹(σB)` -/

variable (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The identification of the block Levi of `B` with that of `σ⁻¹(σB)`: block `i` of the latter
is block `σ⁻¹(σ i) = i` of `B`. -/
def reverseLevi : B.Levi F → (permutedShape (permutedShape B σ) σ⁻¹).Levi F :=
  fun m i => m (σ⁻¹ ((σ⁻¹)⁻¹ i))

theorem reverseLevi_heq (m : B.Levi F) : HEq (reverseLevi B σ m) m := by
  refine Function.hfunext rfl fun i i' hii => ?_
  cases hii
  exact congr_arg_heq m (by simp)

theorem permutedBlocks_reverse_heq (π : Blocks F B) :
    HEq (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) π := by
  refine Function.hfunext rfl fun i i' hii => ?_
  cases hii
  exact congr_arg_heq π (by simp)

theorem permutedParameter_reverse_heq (y : Fin B.length → ℂ) :
    HEq (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ y)) y := by
  refine heq_of_eq (funext fun i => ?_)
  simp [permutedParameter]

/-- Reading a chart of the shape `σ⁻¹(σB)` on the block Levi of `B`. -/
def reverseChart :
    CompactChart F (permutedShape (permutedShape B σ) σ⁻¹) →ₗ[ℂ] CompactChart F B where
  toFun χ k m := χ k (reverseLevi B σ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reverseChart_apply (χ : CompactChart F (permutedShape (permutedShape B σ) σ⁻¹))
    (k : unitaryCompact F N) (m : B.Levi F) :
    reverseChart B σ χ k m = χ k (reverseLevi B σ m) := rfl

variable {B σ}

/-- The slices for the shape `B` of a vector of `I(σ⁻¹(σπ), σ⁻¹ σ y)` are read from its compact
restriction. -/
theorem slice_eq_reverseChart {π : Blocks F B} (y : Fin B.length → ℂ)
    (u : inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ y)))
    (k : unitaryCompact F N) :
    slice B y (u : Langlands.GeneralLinear N F → ℂ) k = reverseChart B σ (compactRestriction u) k := by
  funext m
  rw [reverseChart_apply]
  exact (slice_eq_of_shape_eq (permutedShape_reverse B σ) (reverseLevi B σ) (reverseLevi_heq B σ)
    _ _ (permutedParameter_reverse_heq B σ y) _ _ m).symm

theorem reverseChart_mem_kFiniteLeviProduct (π : Blocks F B) {y}
    (u : inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) y)
    (k : unitaryCompact F N) :
    reverseChart B σ (compactRestriction u) k ∈ kFiniteLeviProduct π :=
  comp_mem_kFiniteLeviProduct_of_shape_eq (permutedShape_reverse B σ) _ π
    (permutedBlocks_reverse_heq B σ π) (reverseLevi B σ) (reverseLevi_heq B σ) _
    (slice_mem_kFiniteLeviProduct u k)

/-! ### Inversions of `σ⁻¹` -/

theorem prod_permutationInversions_inv {m : ℕ} {M : Type*} [CommMonoid M]
    (τ : Equiv.Perm (Fin m)) (G : Fin m × Fin m → M) :
    ∏ kl ∈ permutationInversions m τ⁻¹, G kl =
      ∏ ij ∈ permutationInversions m τ, G (τ ij.2, τ ij.1) := by
  refine Finset.prod_nbij' (fun kl => (τ⁻¹ kl.2, τ⁻¹ kl.1)) (fun ij => (τ ij.2, τ ij.1))
    ?_ ?_ ?_ ?_ ?_
  · intro kl hkl
    simp only [mem_permutationInversions_iff] at hkl ⊢
    refine ⟨hkl.2, ?_⟩
    simpa using hkl.1
  · intro ij hij
    simp only [mem_permutationInversions_iff] at hij ⊢
    refine ⟨hij.2, ?_⟩
    simpa using hij.1
  · intro kl _
    simp
  · intro ij _
    simp
  · intro kl _
    simp

/-- The same identity on the shape `σB`, whose length is that of `B`. -/
theorem prod_permutationInversions_reverse {M : Type*} [CommMonoid M]
    (G : Fin B.length × Fin B.length → M) :
    ∏ kl ∈ permutationInversions (permutedShape B σ).length
        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)), G kl =
      ∏ ij ∈ permutationInversions B.length σ, G (σ ij.2, σ ij.1) :=
  prod_permutationInversions_inv σ G

/-- The parameter `-σt̄` of `I(σπ, ·)` paired with `I(π, t)`. -/
abbrev reverseParameter (t : Fin B.length → ℂ) : Fin (permutedShape B σ).length → ℂ :=
  permutedParameter σ fun i => -star (t i)

theorem reverseParameter_sub (t : Fin B.length → ℂ) (i j : Fin B.length) :
    reverseParameter (σ := σ) t (σ j) - reverseParameter (σ := σ) t (σ i) =
      starRingEnd ℂ (t i - t j) := by
  have hinv : ∀ x, σ⁻¹ (σ x) = x := fun x => by simp
  simp only [reverseParameter, permutedParameter, hinv, map_sub]
  simp
  ring

theorem reverseParameter_cone (t : Fin B.length → ℂ) (c : ℝ)
    (ht : ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re) :
    ∀ kl ∈ permutationInversions (permutedShape B σ).length σ⁻¹,
      c < (reverseParameter (σ := σ) t kl.1 - reverseParameter (σ := σ) t kl.2).re := by
  intro kl hkl
  have h := (mem_permutationInversions_iff _ _ _).mp hkl
  have hij : (σ⁻¹ kl.2, σ⁻¹ kl.1) ∈ permutationInversions B.length σ := by
    refine (mem_permutationInversions_iff _ _ _).mpr ⟨h.2, ?_⟩
    simpa using h.1
  have hk : kl = (σ (σ⁻¹ kl.1), σ (σ⁻¹ kl.2)) := by simp
  rw [hk, reverseParameter_sub, Complex.conj_re]
  exact ht _ hij

/-! ### The normalizing factors of `σ⁻¹` at `-σt̄` -/

variable [MeasurableSpace F] (S : ParameterSystem F)

theorem normalizingFactors_reverse_conj (hP : UnitaryPairFactorConjugationFor F S)
    (a : Fˣ) (π : Blocks F B) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hunit : ∀ i, S.IsUnitarizable (π i)) (c : Fin B.length → ℂ)
    (hc : ∀ i v, (π i).gkRep (-1) v = c i • v)
    (ds : Fin B.length → List S.Param) (hds : IsBlockParameters S π ds)
    (ds' : Fin (permutedShape B σ).length → List S.Param)
    (hds' : IsBlockParameters S (permutedBlocks σ π) ds') (t : Fin B.length → ℂ) :
    starRingEnd ℂ (normalizingNumerator S (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) ds'
        (reverseParameter (σ := σ) t)) =
        normalizingNumerator S σ ds t ∧
      starRingEnd ℂ (normalizingDenominator S (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))
          ds' a (reverseParameter (σ := σ) t)) =
        (∏ ij ∈ permutationInversions B.length σ, c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1) *
          normalizingDenominator S σ ds a t := by
  have key : ∀ x y : Fin B.length, x = y → S.IsParameter (π x) (ds y) := by
    rintro x _ rfl
    exact hds x
  have hpair (i j : Fin B.length) (z : ℂ) :=
    hP a _ _ (π (σ⁻¹ (σ i))) (π (σ⁻¹ (σ j))) (hπ _) (hunit _) (hπ _) (hunit _)
      (c (σ⁻¹ (σ i))) (c (σ⁻¹ (σ j))) (hc _) (hc _) (ds i) (ds' (σ i)) (ds j) (ds' (σ j))
      (key _ _ (by simp)) (hds' (σ i)) (key _ _ (by simp)) (hds' (σ j)) z
  have hinv : ∀ x, σ⁻¹ (σ x) = x := fun x => by simp
  simp only [hinv] at hpair
  constructor
  · unfold normalizingNumerator
    rw [map_prod]
    refine (prod_permutationInversions_reverse (B := B) (σ := σ) _).trans ?_
    refine Finset.prod_congr rfl fun ij _ => ?_
    have h := (hpair ij.1 ij.2 (1 + t ij.1 - t ij.2)).1
    have hsub := reverseParameter_sub (σ := σ) t ij.1 ij.2
    have harg : 1 + reverseParameter (σ := σ) t (σ ij.2) - reverseParameter (σ := σ) t (σ ij.1) =
        starRingEnd ℂ (1 + t ij.1 - t ij.2) := by
      simp only [map_add, map_sub, map_one] at hsub ⊢
      linear_combination hsub
    simp only
    rw [harg]
    exact h
  · unfold normalizingDenominator
    rw [map_prod]
    refine (prod_permutationInversions_reverse (B := B) (σ := σ) _).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ij _ => ?_
    have h := hpair ij.1 ij.2 (t ij.1 - t ij.2)
    have hsub := reverseParameter_sub (σ := σ) t ij.1 ij.2
    simp only
    rw [hsub, map_mul, h.1, h.2]
    ring

end Langlands.NormalizedIntertwining.Archimedean
