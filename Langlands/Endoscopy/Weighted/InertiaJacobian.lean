import Langlands.Endoscopy.Weighted.JacobianSeparator
import Langlands.Endoscopy.Weighted.FacetHyperspecialSplit
import Langlands.Endoscopy.Weighted.TameStage

/-! # Jacobian bound on an integral fibre permuted by inertia -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open LocalGalois LocalGalois.Separable Ngo MvPolynomial

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {k : Type*} [Field k] [Algebra k (extensionIntegers F (SeparableClosure F))]
    {n : ℕ} {α : Type*}

/-- Integral points in one polynomial fibre, each given a multiplier of positive
valuation. Inertia acts by simultaneous permutations on points and multipliers. -/
structure InertiaFibre (f : Fin n → MvPolynomial (Fin n) k) (x : α → Fin n → O)
    (y : α → K) : Prop where
  inj : Function.Injective x
  fibre : ∀ i j a, aeval (x i) (f a) = aeval (x j) (f a)
  stable : ∀ σ ∈ separableInertia F, ∃ e : Equiv.Perm α, ∀ i,
    (∀ a, algebraMap O K (x (e i) a) = σ (algebraMap O K (x i a))) ∧ y (e i) = σ (y i)
  pos : ∀ i, 0 < ν (y i)

namespace InertiaFibre
variable {F} {f : Fin n → MvPolynomial (Fin n) k}
    {x : α → Fin n → extensionIntegers F (SeparableClosure F)} {y : α → SeparableClosure F}

private theorem sum_pos (h : InertiaFibre F f x y) (s : Finset α) : 0 < ν (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AddValuation.map_zero]; exact WithTop.coe_lt_top (0 : ℝ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h.pos i) ih).trans_le (AddValuation.map_add _ _ _)

variable [Fintype α]

private theorem sum_bound (h : InertiaFibre F f x y) : 1 ≤ ν (∑ i, y i) := by
  have hf : (∑ i, y i) ∈ inertiaFixedField F := by
    apply (mem_inertiaFixedField_iff F _).mpr
    intro σ hσ
    obtain ⟨e, he⟩ := h.stable σ hσ
    rw [map_sum]
    exact Fintype.sum_equiv e _ _ (fun i => (he i).2.symm)
  by_cases hz : ∑ i, y i = 0
  · rw [hz, AddValuation.map_zero]
    exact le_top
  have hp := h.sum_pos Finset.univ
  obtain ⟨m, hm⟩ := exists_int_addValuation_of_mem_inertiaFixedField hf hz
  rw [hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
  rw [hm, ← WithTop.coe_one, WithTop.coe_le_coe]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hp
  exact_mod_cast (show (1 : ℤ) ≤ m by omega)

private theorem add_eval {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (z : Fin n → A) (H G : MvPolynomial (Fin n) A) (b : B) :
    g (eval z H) * b + g (eval z G) * b = g (eval z (H + G)) * b := by
  rw [← add_mul]
  exact congrArg (fun t => t * b) ((g.comp (eval z)).map_add' H G).symm

private theorem mul_eval {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (z : Fin n → A) (H : MvPolynomial (Fin n) A) (a : Fin n) (b : B) :
    g (eval z H) * (g (z a) * b) = g (eval z (H * X a)) * b := by
  rw [map_mul, eval_X, map_mul, mul_assoc]

private theorem polynomial_bound (h : InertiaFibre F f x y) (H : MvPolynomial (Fin n) O) :
    1 ≤ ν (∑ i, algebraMap O K (eval (x i) H) * y i) := by
  induction H using MvPolynomial.induction_on generalizing y with
  | C c =>
    refine le_trans ?_ (le_of_eq (congrArg (ν) (show algebraMap O K c * ∑ i, y i = _ from ?_)))
    · rw [AddValuation.map_mul]
      exact h.sum_bound.trans (le_add_of_nonneg_left ((Facet.integers_iff _).mpr ⟨c, rfl⟩))
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [eval_C]
  | add H G ih ig =>
    refine ((le_min (ih h) (ig h)).trans (AddValuation.map_add _ _ _)).trans_eq (congrArg (ν) ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_eval (algebraMap O K) (x i) H G (y i)
  | mul_X H a ih =>
    refine (ih (y := fun i => algebraMap O K (x i a) * y i) ?_).trans_eq (congrArg (ν) ?_)
    swap
    · exact Finset.sum_congr rfl fun i _ => mul_eval (algebraMap O K) (x i) H a (y i)
    refine ⟨h.inj, h.fibre, ?_, ?_⟩
    · intro σ hσ
      obtain ⟨e, he⟩ := h.stable σ hσ
      refine ⟨e, fun i => ⟨(he i).1, ?_⟩⟩
      rw [(he i).1 a, (he i).2, _root_.map_mul σ]
    · intro i
      rw [AddValuation.map_mul]
      exact (h.pos i).trans_le (le_add_of_nonneg_left ((Facet.integers_iff _).mpr ⟨x i a, rfl⟩))

/-- For each point the product of its multiplier with the Jacobian has order
at least one in the normalization of the local field. -/
theorem jacobian_bound (h : InertiaFibre F f x y) (i : α) :
    1 ≤ ν (algebraMap O K (aeval (x i) (polynomialJacobian f))) + ν (y i) := by
  obtain ⟨H, hd, hz⟩ := jacobianSeparator_exists f (x i)
  have hp := h.polynomial_bound H
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), hd, AddValuation.map_mul] at hp
  · exact hp
  · intro j _ hj
    rw [hz _ (h.inj.ne hj) (h.fibre j i), map_zero, zero_mul]

end InertiaFibre
end Langlands.Endoscopy.Weighted
