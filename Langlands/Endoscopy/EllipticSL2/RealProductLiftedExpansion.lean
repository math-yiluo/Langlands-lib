import Langlands.Endoscopy.EllipticSL2.RealProductOrbitalImage
import Langlands.Endoscopy.EllipticSL2.RealProductSourceExpansion

/-! # Expansions of lifted product tests and their ordinary coefficients -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  {Y P : I → Type} (D : ∀ i, Presentation (radicands r d i) (Y i) (P i))

/-- Multiply the mass of each regular rational point by its own factor. -/
def scaleRegularMass (Q : Row d W → ℂˣ) (b : Row d W →₀ ℂ) : Row d W →₀ ℂ :=
  Finsupp.onFinset b.support (fun v => b v * (Q v : ℂ)) fun v hv =>
    Finsupp.mem_support_iff.mpr fun he => hv (by rw [he, zero_mul])

theorem scaleRegularMass_apply (Q : Row d W → ℂˣ) (b : Row d W →₀ ℂ) (v : Row d W) :
    scaleRegularMass Q b v = b v * (Q v : ℂ) := rfl

theorem scaleRegularMass_support (Q : Row d W → ℂˣ) (b : Row d W →₀ ℂ) :
    (scaleRegularMass Q b).support = b.support := by
  ext v
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, scaleRegularMass_apply, mul_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h, (Q v).ne_zero⟩⟩

theorem scaleRegularMass_inv (Q : Row d W → ℂˣ) (b : Row d W →₀ ℂ) :
    scaleRegularMass Q (scaleRegularMass Q⁻¹ b) = b := by
  ext v
  rw [scaleRegularMass_apply, scaleRegularMass_apply, Pi.inv_apply, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]

/-- Lift the ordinary real tests without changing their finite factor. -/
def ascendPair (y : PureTorus r d S) : PureLift Y S := (transport D y.1, y.2)

theorem descendPair_ascendPair :
    descendPair r D ∘ ascendPair r D (S := S) = id := by
  funext y
  exact Prod.ext ((transport D).symm_apply_apply y.1) rfl

variable [Fintype I] (σ : Row d W → ∀ i, P i) (Q : Row d W → ℂˣ)
  (κ : H → ∀ i, P i) (b : Row d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)

/-- Weight each lifted singular mass before grouping equal projections. -/
def scaleLiftMass (κ : H → ∀ i, P i) (c : H → LocalRow d W →₀ ℂ) (k : H) : LocalRow d W →₀ ℂ :=
  (weight D (κ k) : ℂ) • c k

theorem scaleLiftMass_surjective :
    Function.Surjective (scaleLiftMass r D κ (W := W)) := by
  intro c
  refine ⟨fun k => ((weight D (κ k) : ℂ)⁻¹) • c k, funext fun k => ?_⟩
  rw [scaleLiftMass, smul_smul, mul_inv_cancel₀ (weight D (κ k)).ne_zero, one_smul]

variable [Fintype H]

/-- Evaluate at the chosen lifts in both parts of a finite expansion. -/
def liftedExpansion (y : PureLift Y S) : ℂ :=
  Finsupp.linearCombination ℂ (fun v => scaledSample Q y.2 v * read D y.1 (σ v)) b +
    ∑ k, finiteDistribution (c k) y.2 * read D y.1 (κ k)

variable {z : J → Points (radicands r d)} (π : H → J)
  (hσ : ∀ v, project D (σ v) = realPart r v) (hκ : ∀ k, project D (κ k) = z (π k))

include hσ hκ in
theorem liftedExpansion_eq :
    liftedExpansion r D σ Q κ b c = torusExpansion r (scaleLiftMass r D κ c)
      (scaleRegularMass (Q * (weight D ∘ σ)) b) (z := z) π ∘ descendPair r D := by
  funext y
  have h (u : ∀ i, P i) : read D y.1 u =
      ev ((transport D).symm y.1) (project D u) * (weight D u : ℂ) := by
    simpa only [Equiv.apply_symm_apply] using read_transport D ((transport D).symm y.1) u
  simp only [Function.comp_apply, liftedExpansion, torusExpansion, descendPair, distribution,
    Finsupp.linearCombination_apply, Finsupp.sum, scaleRegularMass_support]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [h, hσ, scaleRegularMass_apply, Pi.mul_apply, Units.val_mul, Function.comp_apply,
      scaledSample, smul_eq_mul, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, hκ, scaleLiftMass, finiteDistribution_smul]
    ring

variable [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [Fintype J] [DecidableEq J] (hW : IsOpen W)
  (hz : ∀ j i, (z j i).val.val.im = 0) (hinj : Function.Injective z)

include hσ hκ hW hz hinj in
theorem liftedExpansion_eq_iff [Fintype H']
    (σ' : Row d W → ∀ i, P i) (Q' : Row d W → ℂˣ) (κ' : H' → ∀ i, P i)
    (b' : Row d W →₀ ℂ) (c' : H' → LocalRow d W →₀ ℂ) (π' : H' → J)
    (hσ' : ∀ v, project D (σ' v) = realPart r v) (hκ' : ∀ k, project D (κ' k) = z (π' k)) :
    liftedExpansion r D σ Q κ b c = liftedExpansion r D σ' Q' κ' b' c' ↔
      scaleRegularMass (Q * (weight D ∘ σ)) b = scaleRegularMass (Q' * (weight D ∘ σ')) b' ∧
      gather π 1 (scaleLiftMass r D κ c) = gather π' 1 (scaleLiftMass r D κ' c') := by
  rw [liftedExpansion_eq r D σ Q κ b c π hσ hκ, liftedExpansion_eq r D σ' Q' κ' b' c' π' hσ' hκ',
    ← torusExpansion_eq_iff r hW hz hinj π]
  constructor
  · intro h
    have he := congrArg (fun f => f ∘ ascendPair r D (S := S)) h
    simpa only [Function.comp_assoc, descendPair_ascendPair, Function.comp_id] using he
  · intro h
    rw [h]

variable [DecidableEq I] [Fact (¬ IsSquare d)] (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (b₀ : Row d W →₀ ℂ)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) [∀ i, (dt i).IsHaarMeasure]

include hσ hκ hW hinj in
theorem matching_liftedExpansions_iff :
    (∀ (l : PureSource I S →₀ ℂ) (q : PureLift Y S →₀ ℂ),
      LiftedAgreement r D a t μ dt σ l q →
        Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b₀ μ dt) l =
          Finsupp.linearCombination ℂ (liftedExpansion r D σ Q κ b c) q) ↔
      b₀.mapDomain (traceRow r) = (scaleRegularMass (Q * (weight D ∘ σ)) b).mapDomain (traceRow r) ∧
        CalibratedOrbits r a t μ dt π hz A p (scaleLiftMass r D κ c) := by
  rw [liftedExpansion_eq r D σ Q κ b c π hσ hκ,
    ← matching_expansions_iff r a t μ dt hW hz A hinj π]
  simp_rw [liftedAgreement_iff r D a t μ dt σ hσ]
  constructor
  · intro h l q he
    have ht := h l (q.mapDomain (ascendPair r D))
    rw [← Finsupp.mapDomain_comp, descendPair_ascendPair, Finsupp.mapDomain_id,
      Finsupp.linearCombination_mapDomain, Function.comp_assoc, descendPair_ascendPair,
      Function.comp_id] at ht
    exact ht he
  · intro h l q he
    rw [← Finsupp.linearCombination_mapDomain]
    exact h l _ he

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
