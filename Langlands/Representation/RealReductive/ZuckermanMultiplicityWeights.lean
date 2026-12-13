import Langlands.Representation.Archimedean.BGChaseReps
import Langlands.Representation.RealReductive.ZuckermanCochainWeights
import Langlands.Representation.RealReductive.ZuckermanEuler

/-! # Compact multiplicities as alternating sums of weight multiplicities -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Hom

variable {L V F J : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F] (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (τ : L →ₗ⁅ℂ⁆ Module.End ℂ F) (s : LieSubalgebra ℂ L)
  (b : Basis J ℂ F) (β : J → s →ₗ[ℂ] ℂ)
  (hb : ∀ j (X : s), τ (X : L) (b j) = β j X • b j)

include hb in
theorem hom_mem_weight_iff (χ : s →ₗ[ℂ] ℂ) (p : F →ₗ[ℂ] V) :
    p ∈ lieHomWeightSpace (BGChase.homLie τ π) χ ↔
      ∀ j, p (b j) ∈ lieHomWeightSpace π (χ + β j) := by
  simp only [mem_lieHomWeightSpace]
  constructor
  · intro h j X
    have he := LinearMap.congr_fun (h X) (b j)
    rw [BGChase.homLie_apply, hb, map_smul, LinearMap.smul_apply] at he
    rw [LinearMap.add_apply, add_smul, ← sub_eq_iff_eq_add]
    exact he
  · intro h X
    apply b.ext
    intro j
    rw [BGChase.homLie_apply, hb, map_smul, h j, LinearMap.add_apply, add_smul,
      add_sub_cancel_right, LinearMap.smul_apply]

/-- A map of weight `χ` takes each basis vector of weight `β` independently
to the weight space for `χ + β`. -/
def homWeightEquiv (hb : ∀ j (X : s), τ (X : L) (b j) = β j X • b j) (χ : s →ₗ[ℂ] ℂ) :
    lieHomWeightSpace (BGChase.homLie τ π) χ ≃ₗ[ℂ] (∀ j, lieHomWeightSpace π (χ + β j)) where
  toFun p j := ⟨p.val (b j), (hom_mem_weight_iff π τ s b β hb χ p.val).mp p.property j⟩
  invFun v := ⟨b.constr ℂ (fun j => (v j).val),
    (hom_mem_weight_iff π τ s b β hb χ _).mpr fun j => by
      rw [Basis.constr_basis]
      exact (v j).property⟩
  left_inv p := Subtype.ext (b.ext fun j => b.constr_basis ℂ _ j)
  right_inv v := funext fun j => Subtype.ext (b.constr_basis ℂ _ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hb in
theorem hom_weight_formula [Fintype J]
    (hfin : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ)) (χ : s →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (lieHomWeightSpace (BGChase.homLie τ π) χ) ∧
      finrank ℂ (lieHomWeightSpace (BGChase.homLie τ π) χ) =
        ∑ j, finrank ℂ (lieHomWeightSpace π (χ + β j)) := by
  let (j : J) : FiniteDimensional ℂ (lieHomWeightSpace π (χ + β j)) := hfin _
  let e := homWeightEquiv π τ s b β hb χ
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, ?_⟩
  rw [e.finrank_eq, finrank_pi_fintype]

end Hom

theorem sum_by_card {I : Type*} [LinearOrder I] [Fintype I] (f : Finset I → ℤ)
    (n : ℕ) (hn : Fintype.card I ≤ n) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ∑ u : Set.powersetCard I i, f u.val) =
      ∑ u : Finset I, (-1 : ℤ) ^ u.card * f u := by
  have h (u : Finset I) (_ : u ∈ Finset.univ) : u.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (u.card_le_univ.trans hn))
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_subtype (p := fun u : Finset I => u.card = i) _ (by simp)]
  exact Finset.sum_congr rfl fun u _ => by rw [u.property]

open HarishChandraPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (t : LieSubalgebra ℂ R.kAlgebra)
  {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J]
  (a : Basis I ℂ (R.kAlgebra ⧸ t.toSubmodule)) (α : I → t →ₗ[ℂ] ℂ)
  (b : Basis J ℂ E.Space) (β : J → t →ₗ[ℂ] ℂ)
  (ha : ∀ i (X : t), quotientAd t X (a i) = α i X • a i)
  (hb : ∀ j (X : t), E.lieAction (X : R.kAlgebra) (b j) = β j X • b j)
  (hfin : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace (ρ.comp R.kAlgebra.incl) χ))

include ha hb hfin in
/-- The signed compact multiplicity as a sum over subsets of the quotient basis
and vectors of the compact module basis, assuming concentration in degree `q`. -/
theorem signed_multiplicity_eq_weights (q : ℕ)
    (hvan : ∀ i, i ≠ q → Subsingleton (relativeLieAlgebraCohomology (homAction ρ E) t i)) :
    FiniteDimensional ℂ (E.groupAction.IntertwiningMap (groupAction ρ t q)) ∧
      (-1 : ℤ) ^ q * finrank ℂ (E.groupAction.IntertwiningMap (groupAction ρ t q)) =
        ∑ u : Finset I, (-1 : ℤ) ^ u.card * ∑ j : J,
          (finrank ℂ (lieHomWeightSpace (ρ.comp R.kAlgebra.incl) ((∑ i ∈ u, α i) + β j)) : ℤ) := by
  have h := hom_weight_formula (ρ.comp R.kAlgebra.incl) E.lieAction t b β hb hfin
  have hc (i : ℕ) := cochain_weight_formula (homAction ρ E) t i a α ha (fun χ => (h χ).1)
  refine ⟨finite_compactIntertwiners ρ E t q (hc q).1, ?_⟩
  let n := max q (max (Fintype.card I) (finrank ℂ R.kAlgebra))
  have htop := subsingleton_relativeCochains (homAction ρ E) t (n + 1) (by unfold n; omega)
  rw [signed_multiplicity_eq_euler ρ E t (fun i => (hc i).1) q n (le_max_left _ _) htop
    (fun i _ => hvan i), ← sum_by_card _ n (by unfold n; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hc i).2, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [homAction, (h _).2, Nat.cast_sum]

end Langlands.RealReductive.Zuckerman
