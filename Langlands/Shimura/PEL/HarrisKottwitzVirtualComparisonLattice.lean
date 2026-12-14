import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-! # A periodic lattice of comparisons -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

open IsLocalization
open scoped nonZeroDivisors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {L : Type} [Field L] (R : Type) [CommRing R] [Algebra R L]

section Coordinates

variable {H I : Type} [AddCommMonoid H] [Module L H] [Module R H] [IsScalarTower R L H]
    (f : H →ₗ[L] (I → L))

/-- The submodule where the chosen coordinates take integral values. -/
def integralPart : Submodule R H where
  carrier := {x | ∀ i, IsInteger R (f x i)}
  zero_mem' := by intro i; rw [map_zero]; exact isInteger_zero
  add_mem' := by
    intro x y hx hy i
    rw [map_add]
    exact isInteger_add (hx i) (hy i)
  smul_mem' := by
    intro a x hx i
    rw [← algebraMap_smul L a x, map_smul, algebraMap_smul]
    exact isInteger_smul (hx i)

variable [Finite I] [IsFractionRing R L]

theorem integralPart_fg [IsNoetherianRing R] (hf : Function.Injective f) :
    (integralPart R f).FG := by
  let N := integralPart R f
  have h (x : N) (i : I) : ∃ a : R, algebraMap R L a = f x.val i := x.property i
  choose c hc using h
  let g : N →ₗ[R] (I → R) :=
    { toFun := c
      map_add' := by
        intro x y
        ext i
        apply IsFractionRing.injective R L
        rw [hc, Submodule.coe_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hc, hc]
      map_smul' := by
        intro a x
        ext i
        apply IsFractionRing.injective R L
        rw [hc, Submodule.coe_smul_of_tower, ← algebraMap_smul L a x.val, map_smul,
          Pi.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hc] }
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective g
  intro x y hxy
  apply Subtype.ext
  apply hf
  ext i
  rw [← hc, ← hc, show c x = c y from hxy]

theorem integralPart_span : Submodule.span L (integralPart R f : Set H) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, ha⟩ := exist_integer_multiples_of_finite R⁰ (f x)
  apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units L a)).mp
  apply Submodule.subset_span
  intro i
  rw [map_smul, algebraMap_smul]
  exact ha i

end Coordinates

namespace Comparison

variable {J V S A : Type} [Field J] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S]
    {r : ℕ} (D : Comparison J L V S A r)
    {I B : Type} (v : Module.Basis I J V) (s : Module.Basis B L S)

/-- Coordinates for a comparison in bases on both sides. -/
def coordinates : D.space →ₗ[L] ((I × B) → L) where
  toFun η i := η.val (v i.1) (s i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_injective : Function.Injective (D.coordinates v s) := by
  intro η ξ he
  apply Subtype.ext
  apply v.ext
  intro i
  apply s.ext
  intro j
  exact congrFun he (i, j)

variable [Module R S] [IsScalarTower R L S]

private theorem integral_iff (η : D.space) :
    (∀ i, IsInteger R (D.coordinates v s η i)) ↔
      ∀ i, ∀ z ∈ Submodule.span R (Set.range s), IsInteger R (η.val (v i) z) := by
  constructor
  · intro h i z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact h (i,j)
    | zero => rw [map_zero]; exact isInteger_zero
    | add x y _ _ hx hy => rw [map_add]; exact isInteger_add hx hy
    | smul a x _ hx =>
      rw [← algebraMap_smul L a x, map_smul, algebraMap_smul]
      exact isInteger_smul hx
  · rintro h ⟨i,j⟩
    exact h i _ (Submodule.subset_span (Set.mem_range_self j))

private theorem iterate_value (hπ : Function.Bijective D.π) (η : D.space) (x : V)
    {z w : S} (h : D.F^[r] z = D.π w) :
    (D.operator^[r] η).val x z = D.σ.symm^[r] (η.val x w) := by
  obtain ⟨u, rfl⟩ := hπ.2 z
  rw [D.commπ.iterate_left r u] at h
  rw [D.iterate_period, hπ.1 h]

/-- If the `r`-fold Frobenius image of the lattice agrees with its `π` image,
then the comparison lattice returns to itself after `r` steps. -/
theorem periodic [FiniteDimensional J V] [FiniteDimensional L S]
    (hπ : Function.Bijective D.π)
    (hσ : ∀ a, IsInteger R (D.σ.symm a) ↔ IsInteger R a)
    (hz : D.F^[r] '' (Submodule.span R (Set.range s) : Set S) =
      D.π '' (Submodule.span R (Set.range s) : Set S)) :
    D.operator^[r] '' {η : D.space | ∀ i, IsInteger R (D.coordinates v s η i)} =
      {η : D.space | ∀ i, IsInteger R (D.coordinates v s η i)} := by
  have hs (n : ℕ) (a : L) : IsInteger R (D.σ.symm^[n] a) ↔ IsInteger R a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hσ, ih]
  apply Set.Subset.antisymm
  · rintro _ ⟨η, hη, rfl⟩
    apply (D.integral_iff R v s _).mpr
    intro i z h
    obtain ⟨w, hw, he⟩ := hz.le (Set.mem_image_of_mem _ h)
    rw [D.iterate_value hπ η _ he.symm, hs]
    exact (D.integral_iff R v s η).mp hη i w hw
  · intro ξ hξ
    obtain ⟨η, rfl⟩ := D.operator_surjective.iterate r ξ
    refine ⟨η, (D.integral_iff R v s η).mpr ?_, rfl⟩
    intro i w hw
    obtain ⟨z, h, he⟩ := hz.ge (Set.mem_image_of_mem _ hw)
    have ht := (D.integral_iff R v s _).mp hξ i z h
    rwa [D.iterate_value hπ η _ he, hs] at ht

end Comparison
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
