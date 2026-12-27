import Langlands.Endoscopy.EllipticSL2.RealProductCriterion

/-! # Cancellation among different lifts of a central tuple -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H] [DecidableEq J]
  {d : I → ℝ} {z : J → Points d} (π : H → J)

/-- Total evaluation coefficient over each projected point. -/
def collect (v : H → ℂ) (j : J) : ℂ := ∑ k with π k = j, v k

theorem distribution_collect (v : H → ℂ) :
    distribution (z ∘ π) v = distribution z (collect π v) := by
  funext g
  unfold distribution collect
  rw [← Finset.sum_fiberwise Finset.univ π (fun k => v k * ev g ((z ∘ π) k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [Function.comp_apply, (Finset.mem_filter.mp hk).2]

variable (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)

omit [Fintype J] [DecidableEq J] in
theorem weights_injective {K : I → ℂ} (hK : ∀ i, K i ≠ 0) :
    Function.Injective (weights hz A K) := by
  intro v w he
  funext j
  have h := congrFun (congrFun he j) (fun _ => true)
  unfold weights at h
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) h
  exact div_ne_zero (mul_ne_zero (by simp [sign]) (hK i)) (A j i true).scale_ne_zero

variable [DecidableEq I] [∀ i, Fact (¬ IsSquare (d i))]
  {S : Set (Points d)} (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (d i) (u i))
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (d i)))
  (hu : ∀ i, u i ∉ normSubgroup (d i)) (hν : ∀ i z h, CompatibleOrbits (μ i) (dt i) (ν i z h))
  (hinj : Function.Injective z) (p : J → (I → Bool) → ℂ) (c : H → ℂ)

include hu hν hinj in
theorem genuine_fibres_iff (σ : S → ∀ i, rootCover (d i)) (b : H → ∀ i, rootCover (d i))
    (hσ : ∀ r, project (genuine d) (σ r) = r.val) (hb : ∀ k, project (genuine d) (b k) = z (π k)) :
    let v := collect π fun k => c k * (weight (genuine d) (b k) : ℂ)
    Interpolates (liftedRows (genuine d) (root a t ν hS σ) σ)
      (liftedValues (genuine d) (orbitalSum hz A p) b c) ↔
      p = weights hz A (factors μ dt (realLambda ∘ a) t) v ∧ ∀ j, v j ≠ 0 → z j ∈ closure S := by
  intro v
  rw [lifted_iff (z := z ∘ π) (genuine d) _ b c _ _ σ hσ hb (root_eq hS a t ν μ dt hu hν σ hσ),
    distribution_collect π, orbital_iff hz A μ dt (realLambda ∘ a) t hinj S hS]

variable {ρ : ∀ i, (Extension (d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (d i))
  (χ : ∀ i, (Extension (d i))ˣ →* ℂˣ) (θ : ∀ i, Torus (d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (d i) (χ i)) (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (d i) x) = 1)
  (σ : S → Pairs d) (b : H → Pairs d)
  (hσ : ∀ r, project (genuine d) (roots (σ r)) = r.val)
  (hb : ∀ k, project (genuine d) (roots (b k)) = z (π k))

include hu hν hinj hχ hθ hσ hb in
theorem auxiliary_fibres_iff :
    let v := collect π fun k => c k * (character ρ (b k) : ℂ) * (weight (genuine d) (roots (b k)) : ℂ)
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) (orbitalSum hz A p) (units ∘ b) c) ↔
      p = weights hz A (factors μ dt (realLambda ∘ a) t) v ∧ ∀ j, v j ≠ 0 → z j ∈ closure S := by
  intro v
  rw [comparison_iff hS a t ν hρ χ θ s hχ hθ]
  exact genuine_fibres_iff π hz A hS a t ν μ dt hu hν hinj p _ (roots ∘ σ) (roots ∘ b) hσ hb

variable [∀ i, (dt i).IsHaarMeasure]

include hu hν hinj hχ hθ hσ hb in
/-- For a fixed distribution the discrepancies of the character values may cancel,
but only among lifts of the same tuple. -/
theorem cancellation_iff
    (h : Interpolates (liftedRows (genuine d) (root a t ν hS (roots ∘ σ)) (roots ∘ σ))
      (liftedValues (genuine d) (orbitalSum hz A p) (roots ∘ b) c)) :
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) (orbitalSum hz A p) (units ∘ b) c) ↔
      ∀ j, ∑ k with π k = j, c k * (weight (genuine d) (roots (b k)) : ℂ) *
        ((character ρ (b k) : ℂ) - 1) = 0 := by
  let v := collect π fun k => c k * (weight (genuine d) (roots (b k)) : ℂ)
  let w := collect π fun k => c k * (character ρ (b k) : ℂ) * (weight (genuine d) (roots (b k)) : ℂ)
  let K := factors μ dt (realLambda ∘ a) t
  have hK (i : I) : K i ≠ 0 := real_factor_ne_zero (μ i) (dt i) (t i) (a i)
  have hv : p = weights hz A K v ∧ ∀ j, v j ≠ 0 → z j ∈ closure S :=
    (genuine_fibres_iff π hz A hS a t ν μ dt hu hν hinj p c (roots ∘ σ) (roots ∘ b) hσ hb).mp h
  refine (auxiliary_fibres_iff π hz A hS a t ν μ dt hu hν hinj p c hρ χ θ s hχ hθ σ b hσ hb).trans ?_
  change (p = weights hz A K w ∧ ∀ j, w j ≠ 0 → z j ∈ closure S) ↔ _
  have hw : (p = weights hz A K w ∧ ∀ j, w j ≠ 0 → z j ∈ closure S) ↔ w = v := by
    refine ⟨fun hw => weights_injective hz A hK (hw.1.symm.trans hv.1), ?_⟩
    intro he
    rwa [he]
  rw [hw, funext_iff]
  refine forall_congr' fun j => ?_
  rw [← sub_eq_zero, show w j - v j = ∑ k with π k = j, c k * (weight (genuine d) (roots (b k)) : ℂ) *
      ((character ρ (b k) : ℂ) - 1) from ?_]
  unfold w v collect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
