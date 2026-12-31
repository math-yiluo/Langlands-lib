import Langlands.Stabilization.Local.OutsideUnits

/-! # Convergence and positivity of the outside coefficient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.OutsideUnits

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Spectral AdelicInduction
open Langlands.AlgebraicGeometry.PointTopology Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private theorem single (unit : UnitMass.Statement.{0}) (laws : SourceStabilityLaws.{0})
    {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}
    (B : Class V) (hr : B.Restricted) :
    (∀ v, B.factor v = (B.volume v : ℂ)) ∧
    HasProd B.factor B.outside ∧ B.outside = (B.mass : ℂ) ∧
    0 ≤ B.mass ∧ (0 < B.mass ↔ B.Meets) ∧ (B.Unramified → 0 < B.mass) := by
  have localLaw (v : Away V) := (unit laws (B.A v).X (B.R v) (B.L v).coset
    ⟨((B.L v).U.isCompact.image (continuous_mul_const (B.L v).U.origin)).isClosed,
      isOpenMap_mul_right (B.L v).U.origin _ (B.L v).U.isOpen⟩
    ((B.L v).U.isCompact.image (continuous_mul_const (B.L v).U.origin)) (B.p v)).2.2.2
  have heq (v : Away V) : B.factor v = (B.volume v : ℂ) := (localLaw v).1
  have hnn (v : Away V) : 0 ≤ B.volume v := (localLaw v).2.1
  have hf : Function.HasFiniteMulSupport B.volume := hr
  have hrest (v : Away V) (hv : v ∉ hf.toFinset) : B.volume v = 1 := by
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)
  have hco : B.outside = (B.mass : ℂ) :=
    (finprod_congr heq).trans (map_finprod Complex.ofRealHom hf).symm
  have hprod : HasProd B.factor B.outside := by
    rw [hco, Class.mass, finprod_eq_prod B.volume hf, Complex.ofReal_prod]
    have ht : (∏ v ∈ hf.toFinset, (B.volume v : ℂ)) = ∏ v ∈ hf.toFinset, B.factor v :=
      Finset.prod_congr rfl fun v _ => (heq v).symm
    rw [ht]
    apply hasProd_prod_of_ne_finset_one
    intro v hv
    rw [heq, hrest v hv, Complex.ofReal_one]
  have hiff : 0 < B.mass ↔ B.Meets := by
    rw [Class.mass, finprod_eq_prod B.volume hf]
    constructor
    · intro hp v
      apply (localLaw v).2.2.1.mp
      change 0 < B.volume v
      by_cases hv : v ∈ hf.toFinset
      · refine lt_of_le_of_ne (hnn v) fun hz => hp.ne' ?_
        exact Finset.prod_eq_zero hv hz.symm
      · rw [hrest v hv]
        exact zero_lt_one
    · intro h
      exact Finset.prod_pos fun v _ => (localLaw v).2.2.1.mpr (h v)
  refine ⟨heq, hprod, hco, finprod_nonneg hnn, hiff, ?_⟩
  intro h
  rw [Class.mass, finprod_eq_prod B.volume hf]
  exact Finset.prod_pos fun v _ => (localLaw v).2.2.2 (h v)

theorem outsideUnits : Statement := by
  intro unit laws F _ _ V
  refine ⟨single unit laws, ?_⟩
  intro J T B a ha hs
  have h j (hj : j ∈ T) := single unit laws (B j) (ha j hj).1
  have heq : (∑ j ∈ T, (a j : ℂ) * (B j).outside) = ((∑ j ∈ T, a j * (B j).mass : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [(h j hj).2.2.1, Complex.ofReal_mul]
  have hp : 0 < ∑ j ∈ T, a j * (B j).mass := by
    obtain ⟨j, hj, hδ, hjpos⟩ := hs
    exact Finset.sum_pos' (fun i hi => mul_nonneg (ha i hi).2 (h i hi).2.2.2.1)
      ⟨j, hj, mul_pos hjpos ((h j hj).2.2.2.2.2 hδ)⟩
  exact ⟨heq, hp, heq.symm ▸ Complex.ofReal_ne_zero.mpr hp.ne'⟩

end Langlands.Stabilization.Local.OutsideUnits
