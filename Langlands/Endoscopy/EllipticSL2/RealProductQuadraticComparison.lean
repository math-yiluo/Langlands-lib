import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticDescent

/-! # Comparison on principal lifts with a complementary product -/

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
variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))

/-- Keep the source and finite tests and change the target by local comparison. -/
def principalTestEquiv (S : Finset (FinitePlace K)) :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare hρ))
    (Equiv.refl (SchwartzBruhat (Coordinates S)))

variable [Fintype I]
  (C : (Extension d)ˣ → ℂˣ)
  (hC : ∀ x, C x * character ρ (principalPairs r x) = 1)

include hC in
theorem cancel_correction (x : (Extension d)ˣ) (u v : ℂ) :
    u * (C x : ℂ) *
      (v * (character (ρ) (principalPairs r x) : ℂ)) = u * v := by
  rw [mul_mul_mul_comm, ← Units.val_mul, hC, Units.val_one, mul_one]

variable (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  (X : globalSamples r S d W → (Extension d)ˣ)

include hC hχ hθ in
theorem corrected_rows_eq :
    auxiliaryRows r (scaledSample fun v => C (X (index r v)))
      a t ν (principalPairs r ∘ X) hρ χ θ s ∘ principalTestEquiv r hρ S =
    genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X) := by
  funext y v
  rcases y with ⟨f | g, y⟩
  · have he := auxiliary_eq (globalSamples_regular r S d W) a t ν χ θ s
      (ρ := ρ) hχ hθ (principalPairs r ∘ X) f (index r v)
    exact (congrArg (scaledSample (fun v => C (X (index r v))) y v * ·) he).trans
      (cancel_correction r C hC (X (index r v)) (sample (finiteTest d W) y v) _)
  · have he := read_compare hρ g (principalPairs r (X (index r v)))
    exact (congrArg (scaledSample (fun v => C (X (index r v))) y v * ·) he).trans
      (cancel_correction r C hC (X (index r v)) (sample (finiteTest d W) y v) _)

variable [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (x : H → (Extension d)ˣ)

/-- The genuine coefficients corresponding to given auxiliary coefficients. -/
def genuineMass (x : H → (Extension d)ˣ) (c : H → LocalRow d W →₀ ℂ) (k : H) :=
  ((C (x k))⁻¹ : ℂˣ).val • c k

include hC in
theorem corrected_values_eq :
    finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x) hρ ∘ principalTestEquiv r hρ S =
    finiteGenuineValues r hz A p (genuineMass C x c) (principalPairs r ∘ x) := by
  funext y
  rcases y with ⟨f | g, y⟩
  · rfl
  · change (∑ k, finiteDistribution (c k) y * read (classicalTests hρ) (compare hρ g)
          (units (principalPairs r (x k)))) =
      ∑ k, finiteDistribution (genuineMass C x c k) y *
        read (genuine _) g (roots (principalPairs r (x k)))
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := eq_inv_of_mul_eq_one_right (hC (x k))
    rw [read_compare, he, genuineMass, finiteDistribution_smul]
    ring

include hC hχ hθ in
theorem corrected_interpolation_iff
    (Y : globalSamples r S d W → (Extension d)ˣ) (y : H → (Extension d)ˣ)
    (hY : ∀ v, atReal r (hilbertMap d (X v)) = atReal r (hilbertMap d (Y v)))
    (hy : ∀ k, atReal r (hilbertMap d (x k)) = atReal r (hilbertMap d (y k))) :
    Interpolates (auxiliaryRows r (scaledSample fun v => C (X (index r v)))
      a t ν (principalPairs r ∘ X) hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x)
        hρ) ↔
    Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ Y))
      (finiteGenuineValues r hz A p (genuineMass C x c) (principalPairs r ∘ y)) := by
  rw [← interpolates_equiv_iff (principalTestEquiv r hρ S),
    corrected_rows_eq r hρ C hC a t ν χ θ s hχ hθ X, corrected_values_eq r hρ C hC hz A p c x]
  simp only [genuineRows, finiteGenuineValues, principal_roots_congr r X Y hY,
    principal_roots_congr r x y hy]

variable [Nonempty I] [Fact (¬ IsSquare d)] [DecidableEq J] (π : H → J)
  (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i y h, CompatibleOrbits (μ i) (dt i) (ν i y h))
  (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))

include hC hχ hθ hW hinj hu hν hx in
theorem corrected_measured_iff (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val) :
    Interpolates (auxiliaryRows r (scaledSample fun v => C (X (index r v)))
      a t ν (principalPairs r ∘ X) hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x)
        hρ) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w / (C (x k) : ℂ)) := by
  rw [corrected_interpolation_iff r hρ C hC a t ν χ θ s hχ hθ X hz A p c x X x
    (fun _ => rfl) (fun _ => rfl)]
  have hσ (v : globalSamples r S d W) :
      project (genuine _) (roots ((principalPairs r ∘ X) v)) = v.val :=
    (principalPairs_project r (X v)).trans (hX v)
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  rw [finiteGenuineValues, finite_genuine_iff r hW hz A hinj μ dt t p π (genuineMass C x c) a ν hu hν
    (principalPairs r ∘ X) (principalPairs r ∘ x) hσ hb]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one, genuineMass,
    Finsupp.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv,
    mul_comm _ (C _ : ℂ)⁻¹]

attribute [local instance] quadraticNumberField
variable (ξ : HeckeCharacter (Extension d))

include hχ hθ hW hinj hu hν hx in
/-- The local comparison factors on the selected principal pairs leave exactly
one inverse complementary Hecke product per auxiliary coefficient. -/
theorem quadratic_measured_iff (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val) :
    Interpolates (auxiliaryRows r (scaledSample fun v => quadraticComplement r d ξ (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothQuadraticReal r d ξ) χ θ s)
      (finiteAuxiliaryValues r hz A p c (principalPairs r ∘ x) (smoothQuadraticReal r d ξ)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w / (quadraticComplement r d ξ (x k) : ℂ)) :=
  corrected_measured_iff r (smoothQuadraticReal r d ξ) (quadraticComplement r d ξ)
    (quadratic_product r d ξ) a t ν χ θ s hχ hθ X hz A p c x π hW hinj μ dt hu hν hx hX

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
