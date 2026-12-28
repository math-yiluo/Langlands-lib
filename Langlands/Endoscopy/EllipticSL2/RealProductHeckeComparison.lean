import Langlands.Endoscopy.EllipticSL2.RealProductPrincipal
import Langlands.Endoscopy.EllipticSL2.RealProductHecke

/-! # Orbital comparison and lift independence for Hecke norm pullbacks -/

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
  (ψ : HeckeCharacter K)

/-- Change the real target test, preserving source and finite tests. -/
def heckeComparison (d : K) [∀ i, Fact (¬ IsSquare (radicands r d i))]
    (S : Finset (FinitePlace K)) :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare (smoothHeckeReal ψ r d)))
    (Equiv.refl (SchwartzBruhat (Coordinates S)))

variable [Fintype I]

omit [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))] in
theorem principal_roots_congr {L : Type*} (x y : L → (Extension d)ˣ)
    (h : ∀ k, atReal r (hilbertMap d (x k)) = atReal r (hilbertMap d (y k))) :
    roots ∘ (principalPairs r ∘ x) = roots ∘ (principalPairs r ∘ y) := by
  funext k i
  change rootSection _ (hilbertMap (embedding r i d) (extendUnit (embedding r i) d (x k))) =
    rootSection _ (hilbertMap (embedding r i d) (extendUnit (embedding r i) d (y k)))
  rw [← mapTorus_hilbertMap, ← mapTorus_hilbertMap]
  exact congrArg (rootSection (embedding r i d)) (congrFun (h k) i)

theorem cancel_hecke (x : (Extension d)ˣ) (u v : ℂ) :
    u * (heckeComplement ψ r x : ℂ) *
      (v * (character (heckeReal ψ r d) (principalPairs r x) : ℂ)) = u * v := by
  rw [mul_mul_mul_comm, ← Units.val_mul, hecke_product ψ r, Units.val_one, mul_one]

variable (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  (X : globalSamples r S d W → (Extension d)ˣ)

include hχ hθ in
theorem hecke_rows_eq :
    auxiliaryRows r (scaledSample fun v => heckeComplement ψ r (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothHeckeReal ψ r d) χ θ s ∘ heckeComparison r ψ d S =
    genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X) := by
  funext y v
  rcases y with ⟨f | g, y⟩
  · have he := auxiliary_eq (globalSamples_regular r S d W) a t ν χ θ s
      (ρ := heckeReal ψ r d) hχ hθ (principalPairs r ∘ X) f (index r v)
    exact (congrArg (scaledSample (fun v => heckeComplement ψ r (X (index r v))) y v * ·) he).trans
      (cancel_hecke r ψ (X (index r v)) (sample (finiteTest d W) y v) _)
  · have he := read_compare (smoothHeckeReal ψ r d) g (principalPairs r (X (index r v)))
    exact (congrArg (scaledSample (fun v => heckeComplement ψ r (X (index r v))) y v * ·) he).trans
      (cancel_hecke r ψ (X (index r v)) (sample (finiteTest d W) y v) _)

variable [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (x : H → (Extension d)ˣ)

def heckeMass (c : H → LocalRow d W →₀ ℂ) (x : H → (Extension d)ˣ) (k : H) :=
  (heckeComplement ψ r (x k) : ℂ) • c k

theorem hecke_values_eq :
    finiteAuxiliaryValues r hz A p (heckeMass r ψ c x) (principalPairs r ∘ x)
      (smoothHeckeReal ψ r d) ∘ heckeComparison r ψ d S =
    finiteGenuineValues r hz A p c (principalPairs r ∘ x) := by
  funext y
  rcases y with ⟨f | g, y⟩
  · rfl
  · change (∑ k, finiteDistribution (heckeMass r ψ c x k) y *
        read (classicalTests (smoothHeckeReal ψ r d)) (compare (smoothHeckeReal ψ r d) g)
          (units (principalPairs r (x k)))) =
      ∑ k, finiteDistribution (c k) y * read (genuine _) g (roots (principalPairs r (x k)))
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : finiteDistribution (heckeMass r ψ c x k) y =
        finiteDistribution (c k) y * (heckeComplement ψ r (x k) : ℂ) :=
      (finiteDistribution_smul _ (c k) y).trans (mul_comm _ _)
    exact (congrArg₂ (· * ·) hm (read_compare (smoothHeckeReal ψ r d) g
      (principalPairs r (x k)))).trans (cancel_hecke r ψ (x k) _ _)

include hχ hθ in
theorem hecke_interpolation_iff
    (Y : globalSamples r S d W → (Extension d)ˣ) (y : H → (Extension d)ˣ)
    (hY : ∀ v, atReal r (hilbertMap d (X v)) = atReal r (hilbertMap d (Y v)))
    (hy : ∀ k, atReal r (hilbertMap d (x k)) = atReal r (hilbertMap d (y k))) :
    Interpolates (auxiliaryRows r (scaledSample fun v => heckeComplement ψ r (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothHeckeReal ψ r d) χ θ s)
      (finiteAuxiliaryValues r hz A p (heckeMass r ψ c x) (principalPairs r ∘ x)
        (smoothHeckeReal ψ r d)) ↔
    Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ Y))
      (finiteGenuineValues r hz A p c (principalPairs r ∘ y)) := by
  rw [← interpolates_equiv_iff (heckeComparison r ψ d S),
    hecke_rows_eq r ψ a t ν χ θ s hχ hθ X, hecke_values_eq r ψ hz A p c x]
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

include hχ hθ hW hinj hu hν hx in
theorem hecke_measured_iff (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val) :
    Interpolates (auxiliaryRows r (scaledSample fun v => heckeComplement ψ r (X (index r v)))
      a t ν (principalPairs r ∘ X) (smoothHeckeReal ψ r d) χ θ s)
      (finiteAuxiliaryValues r hz A p (heckeMass r ψ c x) (principalPairs r ∘ x)
        (smoothHeckeReal ψ r d)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w) := by
  rw [hecke_interpolation_iff r ψ a t ν χ θ s hχ hθ X hz A p c x X x
    (fun _ => rfl) (fun _ => rfl)]
  have hσ (v : globalSamples r S d W) :
      project (genuine _) (roots ((principalPairs r ∘ X) v)) = v.val :=
    (principalPairs_project r (X v)).trans (hX v)
  have hb (k : H) : project (genuine _) (roots ((principalPairs r ∘ x) k)) = z (π k) :=
    (principalPairs_project r (x k)).trans (hx k)
  rw [finiteGenuineValues, finite_genuine_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ X) (principalPairs r ∘ x) hσ hb]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
