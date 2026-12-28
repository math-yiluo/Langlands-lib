import Langlands.Endoscopy.EllipticSL2.RealProductGlobalOrbits

/-! # Comparing genuine and auxiliary transfer with finite factors -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.Global Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J X Y : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  (E : Y → Row d W → ℂ)

/-- A change of the finite presentation by any unit on each global sample. -/
theorem coupled_units_iff (E' : Y → Row d W → ℂ) (q : Row d W → ℂˣ)
    (hq : ∀ y u, E' y u = E y u * (q u : ℂ))
    (R : X → globalSamples r S d W → ℂ) (D : X × Y → ℂ) :
    Interpolates (coupled r E' R) D ↔ Interpolates (coupled r E R) D := by
  rw [← interpolates_mul_units_iff (coupled r E R) D q]
  have he : coupled r E' R = fun x u => coupled r E R x u * (q u : ℂ) := by
    funext x u
    rw [coupled, coupled, hq, mul_right_comm]
  rw [he]

variable [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (hW : IsOpen W) (hE : FiniteContinuous E)
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (a t : I → ℝˣ)
  {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i x h, CompatibleOrbits (μ i) (dt i) (ν i x h))
  (p : Y → J → (I → Bool) → ℂ) (c : Y → J → ℂ)
  (σ : globalSamples r S d W → Pairs (radicands r d)) (b : J → Pairs (radicands r d))
  (hσ : ∀ v, project (genuine _) (roots (σ v)) = v.val)
  (hb : ∀ j, project (genuine _) (roots (b j)) = z j)

def genuineRows := coupled r E (liftedRows (genuine (radicands r d))
  (root a t ν (globalSamples_regular r S d W) (roots ∘ σ)) (roots ∘ σ))

def genuineValues := values fun y =>
  liftedValues (genuine (radicands r d)) (orbitalSum hz A (p y)) (roots ∘ b) (c y)

include hW hE hinj hu hν hσ hb in
theorem coupled_genuine_iff :
    Interpolates (genuineRows r E a t ν σ) (genuineValues r hz A p c b) ↔
      (∀ y, p y = rootCoefficients a t μ dt hz A (roots ∘ b) (c y)) ∧
        ∀ j, Interpolates E (fun y => c y j) :=
  coupled_lifted_iff r E hW hE hz A hinj μ dt (realLambda ∘ a) t p c (genuine _)
    (roots ∘ σ) (roots ∘ b) _ hσ hb
    (root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν (roots ∘ σ) hσ)

variable {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)

def auxiliaryRows := coupled r E (liftedRows (classicalTests hρ)
  (auxiliary a t ν ρ χ θ s (globalSamples_regular r S d W) (units ∘ σ)) (units ∘ σ))

def auxiliaryValues := values fun y =>
  liftedValues (classicalTests hρ) (orbitalSum hz A (p y)) (units ∘ b) (c y)

omit [Fact (¬ IsSquare d)] [Nonempty I] [MeasurableSpace (SL(2, ℝ))]
  [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (radicands r d i))] in
include hχ hθ in
theorem coupled_comparison_iff :
    Interpolates (auxiliaryRows r E a t ν σ hρ χ θ s) (auxiliaryValues r hz A p c b hρ) ↔
    Interpolates (genuineRows r E a t ν σ)
      (genuineValues r hz A p (fun y j => c y j * (character ρ (b j) : ℂ)) b) := by
  let e := Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare hρ)
  unfold auxiliaryRows auxiliaryValues genuineRows genuineValues
  apply coupled_equiv_iff r E e _ _ _ _ (fun v => character ρ (σ v))
  · rintro (f | g) v
    · exact auxiliary_eq (globalSamples_regular r S d W) a t ν χ θ s hχ hθ σ f v
    · exact read_compare hρ g (σ v)
  · rintro y (f | g)
    · rfl
    · change (∑ j, c y j * read (classicalTests hρ) (compare hρ g) (units (b j))) = _
      exact Finset.sum_congr rfl fun j _ => by
        rw [read_compare, mul_comm (read _ _ _), mul_assoc]
        rfl

variable [∀ i, (dt i).IsHaarMeasure]

include hW hE hinj hu hν hσ hb hχ hθ in
/-- With genuine interpolation fixed, the auxiliary interpolation holds exactly
when the prescribed target coefficients compensate for the real comparison character. -/
theorem compensation_iff (E' : Y → Row d W → ℂ) (q : Row d W → ℂˣ)
    (hq : ∀ y v, E' y v = E y v * (q v : ℂ)) (c' : Y → J → ℂ)
    (h : Interpolates (genuineRows r E a t ν σ) (genuineValues r hz A p c b)) :
    Interpolates (auxiliaryRows r E' a t ν σ hρ χ θ s) (auxiliaryValues r hz A p c' b hρ) ↔
      ∀ y j, c' y j * (character ρ (b j) : ℂ) = c y j := by
  have h0 : Interpolates (auxiliaryRows r E' a t ν σ hρ χ θ s) (auxiliaryValues r hz A p c' b hρ) ↔
      Interpolates (auxiliaryRows r E a t ν σ hρ χ θ s) (auxiliaryValues r hz A p c' b hρ) :=
    coupled_units_iff r E E' q hq _ _
  rw [h0, coupled_comparison_iff r E hz A a t ν p c' σ b hρ χ θ s hχ hθ]
  constructor
  · intro h'
    have he := coupled_genuine_iff r E hW hE hz A hinj μ dt a t ν hu hν p
    intro y j
    exact congrFun ((rootCoefficients_injective a t μ dt hz A (roots ∘ b))
      (((he _ σ b hσ hb).mp h').1 y |>.symm.trans (((he c σ b hσ hb).mp h).1 y))) j
  · intro hc
    rwa [show (fun y j => c' y j * (character ρ (b j) : ℂ)) = c from funext fun y => funext (hc y)]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
