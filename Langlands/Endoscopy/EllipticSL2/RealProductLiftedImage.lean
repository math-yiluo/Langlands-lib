import Langlands.Endoscopy.EllipticSL2.RealProductImage

/-! # Transfer image on lifts of real torus products -/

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

/-- Pure tests in the chosen real presentations with a finite test. -/
abbrev PureLift (Y : I → Type) (S : Finset (FinitePlace K)) :=
  (∀ i, Y i) × SchwartzBruhat (Coordinates S)

/-- Descend the test in each presentation, retaining the finite factor. -/
def descendPair (y : PureLift Y S) : PureTorus r d S := ((transport D).symm y.1, y.2)

variable [Fintype I]

/-- Sum the actual values on a tuple of lifts, including the finite test. -/
def liftedValue (q : PureLift Y S →₀ ℂ) (w : LocalRow d W) (y : ∀ i, P i) : ℂ :=
  Finsupp.linearCombination ℂ (fun g : PureLift Y S => finiteTest d W g.2 w * read D g.1 y) q

theorem liftedValue_eq (q : PureLift Y S →₀ ℂ) (w : LocalRow d W) (y : ∀ i, P i) :
    liftedValue r D q w y =
      torusValue r (q.mapDomain (descendPair r D)) w (project D y) * (weight D y : ℂ) := by
  rw [liftedValue, torusValue, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := read_transport D ((transport D).symm g.1) y
  rw [Equiv.apply_symm_apply] at h
  simp only [Function.comp_apply, descendPair, h, smul_eq_mul, mul_assoc]

/-- Invariance after the weights of the two lifts have been removed. -/
def LiftedInvariance (W : Set (Coordinates S)) (q : PureLift Y S →₀ ℂ) : Prop :=
  ∀ (w : LocalRow d W) (y y' : ∀ i, P i) (e : I → Bool),
    project D y' = invertAt e (project D y) →
      liftedValue r D q w y' * (weight D y : ℂ) = liftedValue r D q w y * (weight D y' : ℂ)

theorem liftedInvariance_iff (hs : Function.Surjective (project D)) (q : PureLift Y S →₀ ℂ) :
    LiftedInvariance r D W q ↔ ∀ (w : LocalRow d W) (z : Points (radicands r d)) (e : I → Bool),
      torusValue r (q.mapDomain (descendPair r D)) w (invertAt e z) =
        torusValue r (q.mapDomain (descendPair r D)) w z := by
  constructor
  · intro h w z e
    obtain ⟨y,rfl⟩ := hs z
    obtain ⟨y', hy⟩ := hs (invertAt e (project D y))
    have he := h w y y' e hy
    rw [liftedValue_eq, liftedValue_eq, hy, mul_right_comm] at he
    exact mul_right_cancel₀ (weight D y).ne_zero
      (mul_right_cancel₀ (weight D y').ne_zero he)
  · intro h w y y' e hy
    rw [liftedValue_eq, liftedValue_eq, hy, h, mul_right_comm]

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- Match a sum of group products against a sum in the given presentations
on the specified lifts of regular rational points. -/
def LiftedAgreement (σ : Row d W → ∀ i, P i) (l : PureSource I S →₀ ℂ)
    (q : PureLift Y S →₀ ℂ) : Prop :=
  ∀ v, Finsupp.linearCombination ℂ (groupRows r a t μ dt W) l v * (weight D (σ v) : ℂ) =
    liftedValue r D q (localize v) (σ v)

omit [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
theorem liftedAgreement_iff (σ : Row d W → ∀ i, P i) (hσ : ∀ v, project D (σ v) = realPart r v)
    (l : PureSource I S →₀ ℂ) (q : PureLift Y S →₀ ℂ) :
    LiftedAgreement r D a t μ dt σ l q ↔
      RegularAgreement r a t μ dt W l (q.mapDomain (descendPair r D)) := by
  simp only [LiftedAgreement, liftedValue_eq, hσ, torusValue_localize, RegularAgreement]
  exact ⟨fun h => funext fun v => mul_right_cancel₀ (weight D (σ v)).ne_zero (h v),
    fun h v => congrArg (· * (weight D (σ v) : ℂ)) (congrFun h v)⟩

variable [Nonempty I] [Fact (¬ IsSquare d)]

theorem liftedAgreement_iff_all (hW : IsOpen W) (hs : Function.Surjective (project D))
    (σ : Row d W → ∀ i, P i) (hσ : ∀ v, project D (σ v) = realPart r v)
    (l : PureSource I S →₀ ℂ) (q : PureLift Y S →₀ ℂ) :
    LiftedAgreement r D a t μ dt σ l q ↔ ∀ (w : LocalRow d W) (y : ∀ i, P i),
      torusValue r (l.mapDomain (torusPair r a t μ dt)) w (project D y) * (weight D y : ℂ) =
        liftedValue r D q w y := by
  rw [liftedAgreement_iff r D a t μ dt σ hσ, regularAgreement_iff_torusValue r a t μ dt hW]
  constructor
  · intro h w y
    rw [liftedValue_eq, h]
  · intro h w z
    obtain ⟨y, rfl⟩ := hs z
    have he := h w y
    rw [liftedValue_eq] at he
    exact mul_right_cancel₀ (weight D y).ne_zero he

variable [∀ i, (dt i).IsHaarMeasure]

theorem exists_liftedAgreement_iff (hW : IsOpen W) (hs : Function.Surjective (project D))
    (σ : Row d W → ∀ i, P i) (hσ : ∀ v, project D (σ v) = realPart r v)
    (q : PureLift Y S →₀ ℂ) :
    (∃ l, LiftedAgreement r D a t μ dt σ l q) ↔ LiftedInvariance r D W q := by
  simp_rw [liftedAgreement_iff r D a t μ dt σ hσ]
  rw [exists_regularAgreement_iff r a t μ dt hW, liftedInvariance_iff r D hs]

theorem exists_uniformLiftedSource (hs : Function.Surjective (project D)) :
    ∃ s : PureLift Y S → PureSource I S,
    ∀ W : Set (Coordinates S), IsOpen W → ∀ σ : Row d W → ∀ i, P i,
    (∀ v, project D (σ v) = realPart r v) → ∀ q : PureLift Y S →₀ ℂ,
      LiftedAgreement r D a t μ dt σ (q.mapDomain s) q ↔ LiftedInvariance r D W q := by
  obtain ⟨s, h⟩ := exists_uniformSource r a t μ dt (S := S)
  refine ⟨s ∘ descendPair r D, fun W hW σ hσ q => ?_⟩
  rw [liftedAgreement_iff r D a t μ dt σ hσ, Finsupp.mapDomain_comp, h W hW,
    liftedInvariance_iff r D hs]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
