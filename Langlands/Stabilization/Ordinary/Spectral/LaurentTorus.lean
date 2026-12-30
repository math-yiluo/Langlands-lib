import Langlands.Stabilization.Ordinary.Spectral.TorusScalar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Laurent transforms on the complexification of a compact torus -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Torus

variable {ι : Type} [Fintype ι]

/-- The compact real form in the complex torus. -/
def unitaryPoint (t : ι → Circle) : ι → ℂˣ := fun i => Circle.toUnits (t i)

/-- The character of integral exponent `m` on the complex torus. -/
def monomial (m : ι → ℤ) (y : ι → ℂˣ) : ℂ := ↑(∏ i, y i ^ m i)

theorem monomial_zero : monomial (0 : ι → ℤ) = 1 := by
  funext y
  simp [monomial]

theorem monomial_add (m n : ι → ℤ) : monomial (m + n) = monomial m * monomial n := by
  funext y
  simp only [monomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, Pi.mul_apply]

theorem monomial_neg (m : ι → ℤ) (y : ι → ℂˣ) : monomial (-m) y = (monomial m y)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

theorem monomial_mul (m : ι → ℤ) (x y : ι → ℂˣ) :
    monomial m (x * y) = monomial m x * monomial m y := by
  simp only [monomial, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]

/-- Restriction of a Laurent monomial to unitary coordinates. -/
def circleMonomial (m : ι → ℤ) : (ι → Circle) →* Circle where
  toFun t := ∏ i, t i ^ m i
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem continuous_circleMonomial (m : ι → ℤ) : Continuous (circleMonomial m) := by
  change Continuous (fun t : ι → Circle => ∏ i, t i ^ m i)
  fun_prop

theorem monomial_unitary (m : ι → ℤ) (t : ι → Circle) :
    monomial m (unitaryPoint t) = (circleMonomial m t : ℂ) := by
  change (↑(∏ i, (Circle.toUnits (t i)) ^ m i) : ℂ) = ↑(Circle.toUnits (∏ i, t i ^ m i))
  simp only [map_prod, map_zpow]

theorem circleMonomial_ne_one {m : ι → ℤ} (hm : m ≠ 0) : circleMonomial m ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  let : NeZero (m i) := ⟨hi⟩
  have hz : (-1 : Circle) ≠ 1 := by
    intro h
    have hh := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hh
  obtain ⟨x, hx⟩ := (Circle.isQuotientCoveringMap_zpow (m i)).surjective (-1)
  let t : ι → Circle := fun j => if j = i then x else 1
  intro h
  have he : (∏ j, t j ^ m j) = 1 := DFunLike.congr_fun h t
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by simp [t, hj])] at he
  exact hz (hx.symm.trans (by simpa [t] using he))

/-- Laurent polynomials as an algebra of functions on the complex torus. -/
def laurentAlgebra (ι : Type) [Fintype ι] : Subalgebra ℂ ((ι → ℂˣ) → ℂ) :=
  Algebra.adjoin ℂ (Set.range monomial)

theorem monomial_mem (m : ι → ℤ) : monomial m ∈ laurentAlgebra ι :=
  Algebra.subset_adjoin ⟨m, rfl⟩

theorem laurent_span : (laurentAlgebra ι).toSubmodule = Submodule.span ℂ (Set.range monomial) := by
  let S : Submonoid ((ι → ℂˣ) → ℂ) :=
    { carrier := Set.range monomial
      one_mem' := ⟨0, monomial_zero⟩
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨m + n, monomial_add m n⟩ }
  change (Algebra.adjoin ℂ (S : Set ((ι → ℂˣ) → ℂ))).toSubmodule = _
  rw [Algebra.adjoin_eq_span, S.closure_eq]
  rfl

theorem characterSum_of_laurent {p : (ι → ℂˣ) → ℂ} (hp : p ∈ laurentAlgebra ι) :
    IsCharacterSum (fun t => p (unitaryPoint t)) := by
  change p ∈ (laurentAlgebra ι).toSubmodule at hp
  rw [laurent_span] at hp
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let b := (Fintype.equivFin ↥c.support).symm
  refine ⟨_, fun j => circleMonomial (b j).val, fun j => c (b j).val,
    fun _ => continuous_circleMonomial _, fun t => ?_⟩
  dsimp only [Finsupp.sum]
  rw [Finset.sum_apply, ← Finset.sum_attach]
  exact Fintype.sum_equiv b.symm _ _ fun i => by
    simp only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, monomial_unitary]

/-- Each coordinate has a weight for the ambient twists. -/
def twistWeight {B : Type} [AddCommGroup B] (d : ι → B) : (ι → ℤ) →ₗ[ℤ] B where
  toFun m := ∑ i, m i • d i
  map_add' m n := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c m := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

variable {B : Type} [AddCommGroup B] (d : ι → B)

/-- The ambient unramified translation in torus coordinates. -/
def twist (l : B →+ ℝ) (y : ι → ℂˣ) : ι → ℂˣ :=
  unitaryPoint (fun i => Circle.exp (l (d i))) * y

theorem monomial_twist (m : ι → ℤ) (l : B →+ ℝ) (y : ι → ℂˣ) :
    monomial m (twist d l y) = (Circle.exp (l (twistWeight d m)) : ℂ) * monomial m y := by
  rw [twist, monomial_mul, monomial_unitary]
  have he (s : Finset ι) : ∏ i ∈ s, Circle.exp (l (d i)) ^ m i =
      Circle.exp (l (∑ i ∈ s, m i • d i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, map_add, Circle.exp_add, map_zsmul,
        Circle.exp_zsmul]
  exact congrArg (fun z : Circle => (z : ℂ) * monomial m y) (he Finset.univ)

theorem exists_relative_monomial [Module.Finite ℤ B]
    (hr : Module.finrank ℤ B < Fintype.card ι) :
    ∃ m, m ≠ 0 ∧ ∀ l y, monomial m (twist d l y) = monomial m y := by
  have hn : ¬ Function.Injective (twistWeight d) := by
    intro hi
    exact (not_le_of_gt hr) (by simpa using LinearMap.finrank_le_finrank_of_injective hi)
  obtain ⟨m, n, he, hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨m - n, sub_ne_zero.mpr hne, fun l y => ?_⟩
  rw [monomial_twist, map_sub, he, sub_self, map_zero, Circle.exp_zero, Circle.coe_one, one_mul]

/-- On characters the action is an integral change of exponent and
multiplication by a phase coming from a unitary translation. -/
def AffineAction (W : Type) [Group W] (ι : Type) [Fintype ι] [MulAction W (ι → ℂˣ)] : Prop :=
  ∀ w : W, ∃ (σ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (t : ι → Circle), ∀ m y,
    monomial m (w • y) = (circleMonomial m t : ℂ) * monomial (σ m) y

namespace AffineAction

variable {W : Type} [Group W] [MulAction W (ι → ℂˣ)] (h : AffineAction W ι)

include h in
theorem affineCharacters {m : ι → ℤ} (hm : m ≠ 0) :
    AffineCharacters W (monomial m) unitaryPoint := by
  intro w
  obtain ⟨σ, t, he⟩ := h w
  refine ⟨circleMonomial m t, circleMonomial (σ m), continuous_circleMonomial _,
    circleMonomial_ne_one (fun h₀ => hm (σ.injective (h₀.trans (map_zero σ).symm))), fun x => ?_⟩
  rw [he, monomial_unitary]

include h in
theorem mem (m : ι → ℤ) (w : W) :
    (fun y => monomial m (w • y)) ∈ laurentAlgebra ι := by
  obtain ⟨σ, t, he⟩ := h w
  rw [show (fun y => monomial m (w • y)) = (circleMonomial m t : ℂ) • monomial (σ m)
    from funext (he m)]
  exact (laurentAlgebra ι).smul_mem (monomial_mem (σ m)) _

include h in
theorem inv_mem (m : ι → ℤ) (w : W) :
    (fun y => (monomial m (w • y))⁻¹) ∈ laurentAlgebra ι := by
  simpa only [monomial_neg] using h.mem (-m) w

end AffineAction

end Langlands.Stabilization.Ordinary.Spectral.Torus
