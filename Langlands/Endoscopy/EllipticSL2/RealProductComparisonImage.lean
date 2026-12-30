import Langlands.Endoscopy.EllipticSL2.RealProductLiftedImage

/-! # Independent inversions on genuine and auxiliary product tests -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  {Y P : I → Type} (D : ∀ i, Presentation (radicands r d i) (Y i) (P i))

/-- Invert the selected lifts independently. -/
def invertLifts [∀ i, Inv (P i)] (e : I → Bool) (y : ∀ i, P i) : ∀ i, P i :=
  fun i => if e i then (y i)⁻¹ else y i

variable [Fintype I]

theorem liftedInvariance_iff_invert [∀ i, Inv (P i)] (hs : Function.Surjective (project D))
    (hp : ∀ i (y : P i), (D i).project y⁻¹ = ((D i).project y)⁻¹)
    (k : (I → Bool) → (∀ i, P i) → ℂ)
    (hk : ∀ e y, (weight D (invertLifts e y) : ℂ) * k e y = (weight D y : ℂ))
    (q : PureLift Y S →₀ ℂ) :
    LiftedInvariance r D W q ↔ ∀ (w : LocalRow d W) (y : ∀ i, P i) (e : I → Bool),
      liftedValue r D q w (invertLifts e y) * k e y = liftedValue r D q w y := by
  have he (e : I → Bool) (y : ∀ i, P i) : project D (invertLifts e y) = invertAt e (project D y) := by
    funext i
    simp only [project, invertLifts, invertAt]
    split
    · exact hp i _
    · rfl
  rw [liftedInvariance_iff r D hs]
  simp_rw [liftedValue_eq, he, mul_assoc, hk]
  constructor
  · intro h w y e
    rw [h]
  · intro h w z e
    obtain ⟨y,rfl⟩ := hs z
    exact mul_right_cancel₀ (weight D y).ne_zero (h w y e)

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))

omit [Fintype I] in
theorem project_genuine_surjective :
    Function.Surjective (project (genuine (radicands r d))) := by
  intro z
  exact ⟨fun i => rootSection _ (z i), funext fun i => rootProjection_section (z i)⟩

omit [Fintype I] in
theorem project_classical_surjective : Function.Surjective (project (classicalTests hρ)) := by
  intro z
  choose y hy using fun i => hilbertMap_surjective (z i)
  exact ⟨y, funext hy⟩

theorem liftedInvariance_genuine_iff
    (q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) :
    LiftedInvariance r (genuine _) W q ↔
      ∀ (w : LocalRow d W) (y : ∀ i, rootCover (radicands r d i)) (e : I → Bool),
        liftedValue r (genuine _) q w (invertLifts e y) = liftedValue r (genuine _) q w y := by
  have hk (e : I → Bool) (y : ∀ i, rootCover (radicands r d i)) :
      (weight (genuine _) (invertLifts e y) : ℂ) * 1 = (weight (genuine _) y : ℂ) := by
    rw [mul_one]
    apply congrArg Units.val
    refine Finset.prod_congr rfl fun i _ => ?_
    change liftSign _ (if e i then (y i)⁻¹ else y i) = liftSign _ (y i)
    split
    · rw [map_inv]
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      rw [Units.val_mul, ← sq, liftSign_sq, Units.val_one]
    · rfl
  simpa only [mul_one] using (liftedInvariance_iff_invert r (genuine _) (W := W)
    (project_genuine_surjective r) (fun i y => map_inv (rootProjection _) y)
    (fun _ _ => 1) hk q)

/-- The multiplier for inversion at the selected auxiliary coordinates. -/
def inversionTwist (ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
    (e : I → Bool) (y : ∀ i, (Extension (radicands r d i))ˣ) : ℂ :=
  ∏ i, if e i then (ρ i (y i) : ℂ) ^ 2 else 1

theorem liftedInvariance_auxiliary_iff
    (q : PureLift (fun i => realAuxiliaryTests (ρ i)) S →₀ ℂ) :
    LiftedInvariance r (classicalTests hρ) W q ↔
      ∀ (w : LocalRow d W) (y : ∀ i, (Extension (radicands r d i))ˣ) (e : I → Bool),
        liftedValue r (classicalTests hρ) q w (invertLifts e y) * inversionTwist r ρ e y =
          liftedValue r (classicalTests hρ) q w y := by
  refine liftedInvariance_iff_invert r _ (project_classical_surjective r hρ)
    (fun i y => map_inv (hilbertMap _) y) _ ?_ q
  intro e y
  rw [weight, weight, Units.coe_prod, Units.coe_prod, inversionTwist, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (ρ i (if e i then (y i)⁻¹ else y i) : ℂ) * _ = (ρ i (y i) : ℂ)
  split
  · rw [map_inv, sq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · rw [mul_one]

/-- Compare the two presentations without changing the finite test. -/
def comparePair (S : Finset (FinitePlace K)) :=
  Equiv.prodCongr (compare hρ) (Equiv.refl (SchwartzBruhat (Coordinates S)))

omit [Fintype I] in
theorem descendPair_compare :
    descendPair r (classicalTests hρ) ∘ comparePair r hρ S = descendPair r (genuine _) := by
  funext y
  refine Prod.ext ?_ rfl
  funext i
  change (realAuxiliaryTestsEquiv (hρ i)).symm (realTestComparison (hρ i) (y.1 i)) =
    (realGenuineTestsEquiv _).symm (y.1 i)
  simp [realTestComparison]

variable (q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)

theorem liftedInvariance_compare :
    LiftedInvariance r (classicalTests hρ) W (q.mapDomain (comparePair r hρ S)) ↔
      LiftedInvariance r (genuine _) W q := by
  rw [liftedInvariance_iff r _ (project_classical_surjective r hρ),
    liftedInvariance_iff r _ (project_genuine_surjective r)]
  simp only [← Finsupp.mapDomain_comp, descendPair_compare]

variable (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r d i)))

theorem liftedAgreement_compare (l : PureSource I S →₀ ℂ)
    (σ : Row d W → ∀ i, rootCover (radicands r d i))
    (τ : Row d W → ∀ i, (Extension (radicands r d i))ˣ)
    (hσ : ∀ v, project (genuine _) (σ v) = realPart r v)
    (hτ : ∀ v, project (classicalTests hρ) (τ v) = realPart r v) :
    LiftedAgreement r (classicalTests hρ) a t μ dt τ l (q.mapDomain (comparePair r hρ S)) ↔
      LiftedAgreement r (genuine _) a t μ dt σ l q := by
  rw [liftedAgreement_iff r _ a t μ dt τ hτ, liftedAgreement_iff r _ a t μ dt σ hσ,
    ← Finsupp.mapDomain_comp, descendPair_compare]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
