import Langlands.Endoscopy.EllipticSL2.RealProductTransferCriterion

/-! # Fixed genuine and auxiliary test transfers on real products -/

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
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (a t : I → ℝˣ)
  {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))
  (σ : globalSamples r S d W → Pairs (radicands r d))
  (hσ : ∀ v, project (genuine _) (roots (σ v)) = v.val)
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)

/-- Apply the real transfer at every selected place and pass to genuine tests. -/
def genuineTransfer (f : I → groupTests) :=
  transport (genuine _) (transfer μ dt (realLambda ∘ a) t f)

/-- The auxiliary transfer of a pure tensor, independent of all sample lifts. -/
def classicalTransfer (f : I → groupTests) :=
  compare hρ (genuineTransfer r μ dt a t f)

variable [Fintype I] (Q : Row d W → ℂˣ)

include hu hν hσ in
theorem genuineTransfer_read (f : I → groupTests) (v : globalSamples r S d W) :
    root a t ν (globalSamples_regular r S d W) (roots ∘ σ) f v =
      read (genuine _) (genuineTransfer r μ dt a t f) (roots (σ v)) := by
  rw [root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν (roots ∘ σ) hσ,
    genuineTransfer, read_transport, hσ]
  exact congrArg (· * (weight (genuine _) (roots (σ v)) : ℂ))
    (Finset.prod_congr rfl fun i _ =>
      (testTransfer_regular (μ i) (dt i) _ _ _
        (globalSamples_regular r S d W v.val v.property i)).symm)

include hu hν hσ in
theorem genuineTransfer_rows (f : I → groupTests) (y : SchwartzBruhat (Coordinates S)) :
    genuineRows r (scaledSample Q) a t ν σ (.inl f, y) =
    genuineRows r (scaledSample Q) a t ν σ (.inr (genuineTransfer r μ dt a t f), y) :=
  funext fun v => congrArg (scaledSample Q y v * ·)
    (genuineTransfer_read r μ dt a t ν hu hν σ hσ f (index r v))

include hu hν hσ hχ hθ in
theorem classicalTransfer_rows (f : I → groupTests) (y : SchwartzBruhat (Coordinates S)) :
    auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s (.inl f, y) =
    auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s
      (.inr (classicalTransfer r μ dt a t hρ f), y) := by
  funext v
  apply congrArg (scaledSample Q y v * ·)
  change auxiliary a t ν ρ χ θ s (globalSamples_regular r S d W) (units ∘ σ) f (index r v) =
    read (classicalTests hρ) (classicalTransfer r μ dt a t hρ f) (units (σ (index r v)))
  rw [auxiliary_eq _ _ _ _ _ _ _ hχ hθ σ, classicalTransfer, read_compare,
    genuineTransfer_read r μ dt a t ν hu hν σ hσ]

variable [Nonempty I] [Fact (¬ IsSquare d)] [DecidableEq I] [Fintype J] [Fintype H]
  (hW : IsOpen W) {z : J → Points (radicands r d)}
  (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
  (c : H → LocalRow d W →₀ ℂ) (b : H → Pairs (radicands r d))

include hW hσ hu hν in
theorem finiteGenuine_matches_iff :
    MatchesSingular (genuineRows r (scaledSample Q) a t ν σ)
      (finiteGenuineValues r hz A p c b) ↔
    Interpolates (genuineRows r (scaledSample Q) a t ν σ)
      (finiteGenuineValues r hz A p c b) :=
  (interpolation_iff_matchesSingular _ (finiteGenuineValues r hz A p c b) (genuineTransfer r μ dt a t)
    (genuineTransfer_rows r μ dt a t ν hu hν σ hσ Q)
    (interpolate_read_finite r hW (genuine _) (roots ∘ σ) hσ (roots ∘ b) Q c)).symm

include hW hσ hu hν in
theorem finiteGenuine_graph_iff :
    (∀ f y, finiteGenuineValues r hz A p c b (.inl f, y) =
      finiteGenuineValues r hz A p c b (.inr (genuineTransfer r μ dt a t f), y)) ↔
    Interpolates (genuineRows r (scaledSample Q) a t ν σ)
      (finiteGenuineValues r hz A p c b) :=
  (interpolation_iff_graph _ (finiteGenuineValues r hz A p c b) (genuineTransfer r μ dt a t)
    (genuineTransfer_rows r μ dt a t ν hu hν σ hσ Q)
    (interpolate_read_finite r hW (genuine _) (roots ∘ σ) hσ (roots ∘ b) Q c)).symm

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  [Fintype I] [Nonempty I] [Fact (¬ IsSquare d)] [DecidableEq I] [Fintype J] [Fintype H] in
include hσ in
theorem project_units (v : globalSamples r S d W) :
    project (classicalTests hρ) (units (σ v)) = v.val :=
  Eq.trans (b := project (genuine _) (roots (σ v)))
    (funext fun i => (σ v i).property) (hσ v)

include hW hσ hu hν hχ hθ in
theorem finiteAuxiliary_matches_iff :
    MatchesSingular (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c b hρ) ↔
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c b hρ) :=
  (interpolation_iff_matchesSingular _ (finiteAuxiliaryValues r hz A p c b hρ)
    (classicalTransfer r μ dt a t hρ)
    (classicalTransfer_rows r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q)
    (interpolate_read_finite r hW (classicalTests hρ) (units ∘ σ)
      (project_units r σ hσ hρ) (units ∘ b) Q c)).symm

include hW hσ hu hν hχ hθ in
theorem finiteAuxiliary_graph_iff :
    (∀ f y, finiteAuxiliaryValues r hz A p c b hρ (.inl f, y) =
      finiteAuxiliaryValues r hz A p c b hρ (.inr (classicalTransfer r μ dt a t hρ f), y)) ↔
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c b hρ) :=
  (interpolation_iff_graph _ (finiteAuxiliaryValues r hz A p c b hρ) (classicalTransfer r μ dt a t hρ)
    (classicalTransfer_rows r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q)
    (interpolate_read_finite r hW (classicalTests hρ) (units ∘ σ)
      (project_units r σ hσ hρ) (units ∘ b) Q c)).symm

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
