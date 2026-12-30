import Langlands.Endoscopy.EllipticSL2.RealProductComparisonImage
import Langlands.Endoscopy.EllipticSL2.RealProductFiniteTransfer

/-! # The regular orbital image in genuine and auxiliary presentations -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  {Y P : I → Type} (D : ∀ i, Presentation (radicands r d i) (Y i) (P i))

/-- Compare two independent finite combinations using the orbital rows themselves. -/
def OrbitalAgreement
    (R : ((I → groupTests) ⊕ (∀ i, Y i)) × SchwartzBruhat (Coordinates S) → Row d W → ℂ)
    (l : PureSource I S →₀ ℂ) (q : PureLift Y S →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ R (l.mapDomain fun x => (.inl x.1, x.2)) =
    Finsupp.linearCombination ℂ R (q.mapDomain fun x => (.inr x.1, x.2))

variable [Fintype I]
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
  (Q : Row d W → ℂˣ)

theorem orbitalAgreement_iff
    (R : ((I → groupTests) ⊕ (∀ i, Y i)) × SchwartzBruhat (Coordinates S) → Row d W → ℂ)
    (τ : Row d W → ∀ i, P i) (hτ : ∀ v, project D (τ v) = realPart r v)
    (hread : ∀ g y v, R (.inr g, y) v = scaledSample Q y v * read D g (τ v))
    (hmatch : ∀ f y, R (.inl f, y) = R (.inr (transport D (transfer μ dt (realLambda ∘ a) t f)), y))
    (l : PureSource I S →₀ ℂ) (q : PureLift Y S →₀ ℂ) :
    OrbitalAgreement R l q ↔ LiftedAgreement r D a t μ dt τ l q := by
  have hleft (x : PureSource I S) (v : Row d W) :
      R (.inl x.1, x.2) v = groupRows r a t μ dt W x v * (weight D (τ v) : ℂ) * (Q v : ℂ) := by
    rw [hmatch, hread, read_transport, hτ, groupRows_eq]
    simp only [Function.comp_apply, torusPair, torusRows, scaledSample]
    ring
  have hright (x : PureLift Y S) (v : Row d W) :
      R (.inr x.1, x.2) v = finiteTest d W x.2 (localize v) * read D x.1 (τ v) * (Q v : ℂ) := by
    rw [hread, scaledSample, sample, mul_right_comm]
  rw [OrbitalAgreement, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    funext_iff, LiftedAgreement]
  apply forall_congr' fun v => ?_
  conv_rhs => rw [← mul_left_inj' (Q v).ne_zero]
  simp only [liftedValue, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, hleft, hright, Finset.sum_mul, mul_assoc]

variable (l : PureSource I S →₀ ℂ)
  (q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)
  (p : PureLift (fun i => realAuxiliaryTests (ρ i)) S →₀ ℂ)

include hu hν hσ in
theorem genuineOrbitalAgreement_iff :
    OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q ↔
    LiftedAgreement r (genuine _) a t μ dt (roots ∘ σ ∘ index r) l q :=
  orbitalAgreement_iff r (genuine _) μ dt a t Q _ _ (fun v => hσ (index r v))
    (fun _ _ _ => rfl) (genuineTransfer_rows r μ dt a t ν hu hν σ hσ Q) l q

include hu hν hσ hχ hθ in
theorem auxiliaryOrbitalAgreement_iff :
    OrbitalAgreement (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s) l p ↔
    LiftedAgreement r (classicalTests hρ) a t μ dt (units ∘ σ ∘ index r) l p := by
  refine orbitalAgreement_iff r (classicalTests hρ) μ dt a t Q _ _
    (fun v => project_units r σ hσ hρ (index r v)) (fun _ _ _ => rfl) ?_ l p
  intro f y
  have hc : classicalTransfer r μ dt a t hρ f =
      transport (classicalTests hρ) (transfer μ dt (realLambda ∘ a) t f) := by
    funext i
    exact realTestComparison_genuine (hρ i) (transfer μ dt (realLambda ∘ a) t f i)
  rw [← hc, classicalTransfer_rows r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q]

variable (τ : globalSamples r S d W → Pairs (radicands r d))
  (hτ : ∀ v, project (genuine _) (roots (τ v)) = v.val) (Q' : Row d W → ℂˣ)

include hu hν hσ hτ hχ hθ in
theorem orbitalAgreement_compare :
    OrbitalAgreement (auxiliaryRows r (scaledSample Q') a t ν τ hρ χ θ s)
      l (q.mapDomain (comparePair r hρ S)) ↔
    OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q := by
  rw [auxiliaryOrbitalAgreement_iff r μ dt a t ν hu hν τ hτ hρ χ θ s hχ hθ Q',
    genuineOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ Q]
  exact liftedAgreement_compare r hρ q a t μ dt l _ _ (fun v => hσ (index r v))
    (fun v => project_units r τ hτ hρ (index r v))

variable [Nonempty I] [Fact (¬ IsSquare d)] [∀ i, (dt i).IsHaarMeasure] (hW : IsOpen W)

include hu hν hσ hW in
theorem exists_genuineOrbitalAgreement_iff :
    (∃ l, OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q) ↔
      ∀ (w : LocalRow d W) (y : ∀ i, rootCover (radicands r d i)) (e : I → Bool),
        liftedValue r (genuine _) q w (invertLifts e y) = liftedValue r (genuine _) q w y := by
  simp_rw [genuineOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ Q]
  rw [exists_liftedAgreement_iff r _ a t μ dt hW (project_genuine_surjective r) (roots ∘ σ ∘ index r)
    (fun v => hσ (index r v)), liftedInvariance_genuine_iff]

include hu hν hσ hχ hθ hW in
theorem exists_auxiliaryOrbitalAgreement_iff :
    (∃ l, OrbitalAgreement (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s) l p) ↔
      ∀ (w : LocalRow d W) (y : ∀ i, (Extension (radicands r d i))ˣ) (e : I → Bool),
        liftedValue r (classicalTests hρ) p w (invertLifts e y) * inversionTwist r ρ e y =
          liftedValue r (classicalTests hρ) p w y := by
  simp_rw [auxiliaryOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q]
  rw [exists_liftedAgreement_iff r _ a t μ dt hW (project_classical_surjective r hρ)
    (units ∘ σ ∘ index r)
    (fun v => project_units r σ hσ hρ (index r v)), liftedInvariance_auxiliary_iff]

include hu hν hσ hτ hχ hθ hW in
theorem exists_commonOrbitalAgreement_iff :
    (∃ l, OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q ∧
      OrbitalAgreement (auxiliaryRows r (scaledSample Q') a t ν τ hρ χ θ s)
        l (q.mapDomain (comparePair r hρ S))) ↔
      ∀ (w : LocalRow d W) (y : ∀ i, rootCover (radicands r d i)) (e : I → Bool),
        liftedValue r (genuine _) q w (invertLifts e y) = liftedValue r (genuine _) q w y := by
  simp_rw [orbitalAgreement_compare r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q _ q τ hτ Q',
    and_self]
  exact exists_genuineOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ Q q hW

set_option maxHeartbeats 500000 in
include hu hν hχ hθ in
theorem exists_uniformOrbitalSource :
    ∃ F : PureLift (fun i => realGenuineTests (radicands r d i)) S → PureSource I S,
      ∀ W : Set (Coordinates S), IsOpen W →
      ∀ σ τ : globalSamples r S d W → Pairs (radicands r d),
      (∀ v, project (genuine _) (roots (σ v)) = v.val) →
      (∀ v, project (genuine _) (roots (τ v)) = v.val) →
      ∀ (Q Q' : Row d W → ℂˣ) (q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ),
        (OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) (q.mapDomain F) q ∧
          OrbitalAgreement (auxiliaryRows r (scaledSample Q') a t ν τ hρ χ θ s)
            (q.mapDomain F) (q.mapDomain (comparePair r hρ S))) ↔
        LiftedInvariance r (genuine _) W q := by
  obtain ⟨F,hF⟩ := exists_uniformLiftedSource r (genuine (radicands r d)) a t μ dt
    (project_genuine_surjective r (d := d)) (S := S)
  refine ⟨F, fun W hW σ τ hσ hτ Q Q' q => ?_⟩
  rw [orbitalAgreement_compare r μ dt a t ν hu hν σ hσ hρ χ θ s hχ hθ Q (q.mapDomain F) q τ hτ Q',
    and_self, genuineOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ Q]
  exact hF W hW (roots ∘ σ ∘ index r) (fun v => hσ (index r v)) q

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
