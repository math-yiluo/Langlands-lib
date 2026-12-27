import Langlands.Endoscopy.EllipticSL2.RealProductLift

/-! # The product comparison character on real elliptic orbital samples -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
set_option autoImplicit false

variable {I : Type*} [Fintype I] {d : I → ℝ} [∀ i, Fact (¬ IsSquare (d i))]
  {S : Set (Points d)} (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (d i) (u i))

abbrev Pairs (d : I → ℝ) := ∀ i, auxiliaryPullback (d i)

/-- Product of genuine orbital sums over the regular coordinates. -/
def root (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0) (σ : S → ∀ i, rootCover (d i))
    (f : I → groupTests) (r : S) : ℂ :=
  ∏ i, rootOrbitSum (ν i (r.val i) (hS r.val r.property i)) (f i).val AbsoluteValue.abs
    (realLambda (a i)) (t i) (σ r i)

variable {ρ : ∀ i, (Extension (d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (d i))
  (χ : ∀ i, (Extension (d i))ˣ →* ℂˣ) (θ : ∀ i, Torus (d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (d i) (χ i)) (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (d i) x) = 1)

/-- Product of auxiliary orbital sums over the same regular coordinates. -/
def auxiliary (ρ : ∀ i, (Extension (d i))ˣ →* ℂˣ)
    (χ : ∀ i, (Extension (d i))ˣ →* ℂˣ) (θ : ∀ i, Torus (d i) →* ℂˣ) (s : I → ℝˣ)
    (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0) (τ : S → ∀ i, (Extension (d i))ˣ)
    (f : I → groupTests) (r : S) : ℂ :=
  ∏ i, auxiliaryOrbitSum (ν i (r.val i) (hS r.val r.property i)) (f i).val AbsoluteValue.abs
    (realLambda (a i)) (t i) (ρ i) (χ i) (θ i) (s i) (τ r i)

/-- Product of the local comparison characters at a tuple in the fibre product. -/
def character (ρ : ∀ i, (Extension (d i))ˣ →* ℂˣ) : Pairs d →* ℂˣ where
  toFun y := ∏ i, auxiliaryMu (ρ i) (localStatement.2.1 (d i)).1 (y i)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

def roots (y : Pairs d) : ∀ i, rootCover (d i) := fun i => (y i).val.2

def units (y : Pairs d) : ∀ i, (Extension (d i))ˣ := fun i => (y i).val.1

abbrev genuine (d : I → ℝ) [∀ i, Fact (¬ IsSquare (d i))] := fun i => Presentation.genuine (d i)

abbrev classicalTests (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (d i)) :=
  fun i => Presentation.auxiliary (hρ i)

def compare : (∀ i, realGenuineTests (d i)) ≃ (∀ i, realAuxiliaryTests (ρ i)) :=
  Equiv.piCongrRight fun i => (realTestComparison (hρ i)).toEquiv

theorem read_compare (g : ∀ i, realGenuineTests (d i)) (b : Pairs d) :
    read (classicalTests hρ) (compare hρ g) (units b) =
      read (genuine d) g (roots b) * (character ρ b : ℂ) := by
  change (∏ i, (realTestComparison (hρ i) (g i)).val.val (b i).val.1) =
    (∏ i, (g i).val.val (b i).val.2) * ((∏ i, auxiliaryMu (ρ i) (localStatement.2.1 (d i)).1 (b i) : ℂˣ) : ℂ)
  simp only [realTestComparison_apply, Finset.prod_mul_distrib, Units.coe_prod]

include hχ hθ in
theorem auxiliary_eq (σ : S → Pairs d) (f : I → groupTests) (r : S) :
    auxiliary a t ν ρ χ θ s hS (units ∘ σ) f r =
      root a t ν hS (roots ∘ σ) f r * (character ρ (σ r) : ℂ) := by
  change _ = _ * ((∏ i, auxiliaryMu (ρ i) (localStatement.2.1 (d i)).1 (σ r i) : ℂˣ) : ℂ)
  rw [root, Units.coe_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    auxiliaryOrbitSum_eq _ _ _ _ _ _ _ _ _ (localStatement.2.1 (d i)).1 (hχ i) (hθ i) (σ r i)

variable {J : Type*} [Fintype J] (B : (I → groupTests) → ℂ) (σ : S → Pairs d)
  (b : J → Pairs d) (c : J → ℂ)

include hχ hθ in
/-- The source distribution stays fixed. A different product character is allowed at each
prescribed tuple, regardless of the character values at the regular samples. -/
theorem comparison_iff :
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) B (units ∘ b) c) ↔
    Interpolates (liftedRows (genuine d) (root a t ν hS (roots ∘ σ)) (roots ∘ σ))
      (liftedValues (genuine d) B (roots ∘ b) (fun j => c j * (character ρ (b j) : ℂ))) := by
  let e := Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare hρ)
  let E := liftedRows (genuine d) (root a t ν hS (roots ∘ σ)) (roots ∘ σ)
  have hr : liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ) ∘ e =
      fun x r => E x r * (character ρ (σ r) : ℂ) := by
    funext x r
    cases x with
    | inl f => exact auxiliary_eq hS a t ν χ θ s hχ hθ σ f r
    | inr g => exact read_compare hρ g (σ r)
  have hv : liftedValues (classicalTests hρ) B (units ∘ b) c ∘ e =
      liftedValues (genuine d) B (roots ∘ b) (fun j => c j * (character ρ (b j) : ℂ)) := by
    funext x
    cases x with
    | inl f => rfl
    | inr g =>
      change (∑ j, c j * read (classicalTests hρ) (compare hρ g) (units (b j))) =
        ∑ j, c j * (character ρ (b j) : ℂ) * read (genuine d) g (roots (b j))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [read_compare, mul_comm (read _ _ _), mul_assoc]
  rw [← interpolates_equiv_iff e, hr, hv, interpolates_mul_units_iff E _ (fun r => character ρ (σ r))]

include hχ hθ in
theorem comparison_inverse_iff :
    Interpolates (liftedRows (genuine d) (root a t ν hS (roots ∘ σ)) (roots ∘ σ))
      (liftedValues (genuine d) B (roots ∘ b) c) ↔
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) B (units ∘ b) (fun j => c j / (character ρ (b j) : ℂ))) := by
  rw [comparison_iff hS a t ν hρ χ θ s hχ hθ]
  simp only [div_mul_cancel₀ _ (Units.ne_zero _)]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
