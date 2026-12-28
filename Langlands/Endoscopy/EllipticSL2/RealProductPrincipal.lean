import Langlands.Endoscopy.EllipticSL2.RealProductFiniteComparison
import Langlands.Endoscopy.EllipticSL2.RealProductNorm

/-! # Exact equality of principal orbital rows after comparison -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}

theorem atReal_injective [Nonempty I] : Function.Injective (atReal r (d := d)) := by
  intro z z' h
  let i := Classical.choice (inferInstance : Nonempty I)
  apply Cayley.coords_injective d
  exact Prod.ext
    ((embedding r i).injective (congrArg (fun v => v.val.val.re) (congrFun h i)))
    ((embedding r i).injective (congrArg (fun v => v.val.val.im) (congrFun h i)))

theorem exists_sample_unit [Fact (¬ IsSquare d)] (v : globalSamples r S d W) :
    ∃ x : (Extension d)ˣ, atReal r (hilbertMap d x) = v.val := by
  obtain ⟨z, _, _, hz⟩ := v.property
  obtain ⟨x, hx⟩ := hilbertMap_surjective z
  exact ⟨x, by rw [hx, hz]⟩

/-- Choose an extension unit over each real projection of a globally sampled point. -/
def sampleUnit [Fact (¬ IsSquare d)] (v : globalSamples r S d W) :=
  (exists_sample_unit r v).choose

theorem sampleUnit_index [Nonempty I] [Fact (¬ IsSquare d)] (v : Row d W) :
    hilbertMap d (sampleUnit r (index r v)) = v.val :=
  atReal_injective r (exists_sample_unit r (index r v)).choose_spec

def finiteProduct (x : (Extension d)ˣ) : ℂˣ := ∏ᶠ v, finiteModulus x v

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem smoothModulus (d : K) [∀ i, Fact (¬ IsSquare (radicands r d i))] :
    ∀ i, (fun y => (modulus (radicands r d i) y : ℂ)) ∈ smoothUnits (radicands r d i) :=
  fun _ => modulus_smooth _

theorem sampleUnit_project [Fact (¬ IsSquare d)] (v : globalSamples r S d W) :
    project (genuine _) (roots (principalPairs r (sampleUnit r v))) = v.val :=
  (principalPairs_project r _).trans (exists_sample_unit r v).choose_spec

/-- Change the real target test, preserving source and finite tests. -/
def principalComparison (d : K) [∀ i, Fact (¬ IsSquare (radicands r d i))]
    (S : Finset (FinitePlace K)) :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare (smoothModulus r d)))
    (Equiv.refl (SchwartzBruhat (Coordinates S)))

variable [Fintype I] (hr : Function.Surjective (fun i => (r i).val))

theorem principal_weight (x : (Extension d)ˣ) :
    weight (genuine _) (roots (principalPairs r x)) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact liftSign_section (localStatement.2.1 (radicands r d i)).1
    (hilbertMap _ (extendUnit (embedding r i) d x))

include hr in
theorem cancel_principal (x : (Extension d)ˣ) (u v : ℂ) :
    u * (finiteProduct x : ℂ) *
      (v * (character (fun i => modulus (radicands r d i)) (principalPairs r x) : ℂ)) = u * v := by
  rw [mul_mul_mul_comm, ← Units.val_mul, finiteProduct, principal_product r hr,
    Units.val_one, mul_one]

variable (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  (X : globalSamples r S d W → (Extension d)ˣ)

include hr hχ hθ in
theorem principal_rows_eq :
    auxiliaryRows r (scaledSample fun v => finiteProduct (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothModulus r d) χ θ s ∘ principalComparison r d S =
    genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X) := by
  funext y v
  rcases y with ⟨f | g, y⟩
  · have he := auxiliary_eq (globalSamples_regular r S d W) a t ν χ θ s
      (ρ := fun i => modulus (radicands r d i)) hχ hθ (principalPairs r ∘ X) f (index r v)
    exact (congrArg (scaledSample (fun v => finiteProduct (X (index r v))) y v * ·) he).trans
      (cancel_principal r hr (X (index r v)) (sample (finiteTest d W) y v) _)
  · have he := read_compare (smoothModulus r d) g (principalPairs r (X (index r v)))
    exact (congrArg (scaledSample (fun v => finiteProduct (X (index r v))) y v * ·) he).trans
      (cancel_principal r hr (X (index r v)) (sample (finiteTest d W) y v) _)

variable [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (x : H → (Extension d)ˣ)

def principalMass (c : H → LocalRow d W →₀ ℂ) (x : H → (Extension d)ˣ) (k : H) :=
  (finiteProduct (x k) : ℂ) • c k

include hr in
theorem principal_values_eq :
    finiteAuxiliaryValues r hz A p (principalMass c x) (principalPairs r ∘ x)
      (smoothModulus r d) ∘ principalComparison r d S =
    finiteGenuineValues r hz A p c (principalPairs r ∘ x) := by
  funext y
  rcases y with ⟨f | g, y⟩
  · rfl
  · change (∑ k, finiteDistribution (principalMass c x k) y *
        read (classicalTests (smoothModulus r d)) (compare (smoothModulus r d) g)
          (units (principalPairs r (x k)))) =
      ∑ k, finiteDistribution (c k) y * read (genuine _) g (roots (principalPairs r (x k)))
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : finiteDistribution (principalMass c x k) y =
        finiteDistribution (c k) y * (finiteProduct (x k) : ℂ) :=
      (finiteDistribution_smul _ (c k) y).trans (mul_comm _ _)
    exact (congrArg₂ (· * ·) hm (read_compare (smoothModulus r d) g
      (principalPairs r (x k)))).trans (cancel_principal r hr (x k) _ _)

include hr hχ hθ in
theorem principal_interpolation_iff :
    Interpolates (auxiliaryRows r (scaledSample fun v => finiteProduct (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p (principalMass c x) (principalPairs r ∘ x)
        (smoothModulus r d)) ↔
    Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X))
      (finiteGenuineValues r hz A p c (principalPairs r ∘ x)) := by
  rw [← interpolates_equiv_iff (principalComparison r d S),
    principal_rows_eq r hr a t ν χ θ s hχ hθ X, principal_values_eq r hr hz A p c x]

variable [Nonempty I] [Fact (¬ IsSquare d)] [DecidableEq J] (π : H → J)
  (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i y h, CompatibleOrbits (μ i) (dt i) (ν i y h))
  (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))

include hr hχ hθ hW hinj hu hν hx in
theorem principal_measured_iff :
    Interpolates (auxiliaryRows r (scaledSample fun v : Row d W => finiteProduct (sampleUnit r (index r v)))
      a t ν (principalPairs r ∘ sampleUnit r) (smoothModulus r d) χ θ s)
      (finiteAuxiliaryValues r hz A p (principalMass c x) (principalPairs r ∘ x)
        (smoothModulus r d)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w) := by
  rw [principal_interpolation_iff r hr a t ν χ θ s hχ hθ (sampleUnit r) hz A p c x]
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  rw [finiteGenuineValues, finite_genuine_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ sampleUnit r) (principalPairs r ∘ x) (sampleUnit_project r) hb]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
