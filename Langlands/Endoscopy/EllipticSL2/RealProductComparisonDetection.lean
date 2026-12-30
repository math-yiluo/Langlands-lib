import Langlands.Endoscopy.EllipticSL2.RealProductTransferDetection

/-! # Detecting comparison of distributions on genuine and auxiliary tests -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)} [Fintype I]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))

/-- Test the comparison of the two functionals on the genuine transfer image. -/
def CompareOnImage (W : Set (Coordinates S))
    (L : PureLift (fun i => realGenuineTests (radicands r d i)) S → ℂ)
    (L' : PureLift (fun i => realAuxiliaryTests (ρ i)) S → ℂ) : Prop :=
  ∀ q, LiftedInvariance r (genuine _) W q → Finsupp.linearCombination ℂ L q =
    Finsupp.linearCombination ℂ L' (q.mapDomain (comparePair r hρ S))

omit [Fintype I] in
theorem comparePair_ascendPair :
    comparePair r hρ S ∘ ascendPair r (genuine _) = ascendPair r (classicalTests hρ) := by
  funext y
  refine Prod.ext ?_ rfl
  funext i
  exact realTestComparison_genuine (hρ i) (y.1 i)

theorem compareOnImage_descend (L L' : PureTorus r d S → ℂ) :
    CompareOnImage r hρ W (L ∘ descendPair r (genuine _)) (L' ∘ descendPair r (classicalTests hρ)) ↔
      AgreeOnImage r d W L L' := by
  simp only [CompareOnImage, liftedInvariance_iff r _ (project_genuine_surjective r),
    Finsupp.linearCombination_mapDomain, Function.comp_assoc, descendPair_compare]
  constructor
  · intro h q hq
    have he := h (q.mapDomain (ascendPair r (genuine _)))
    simp only [← Finsupp.mapDomain_comp, descendPair_ascendPair, Finsupp.mapDomain_id,
      Finsupp.linearCombination_mapDomain, Function.comp_assoc, Function.comp_id] at he
    exact he hq
  · intro h q hq
    simpa only [Finsupp.linearCombination_mapDomain] using h (q.mapDomain (descendPair r (genuine _))) hq

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)

section
variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) [∀ i, (dt i).IsHaarMeasure]
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))
  (σ : globalSamples r S d W → Pairs (radicands r d))
  (hσ : ∀ v, project (genuine _) (roots (σ v)) = v.val)

include hW hu hν hσ in
theorem compareOnImage_iff_orbital (Q : Row d W → ℂˣ)
    (L : PureLift (fun i => realGenuineTests (radicands r d i)) S → ℂ)
    (L' : PureLift (fun i => realAuxiliaryTests (ρ i)) S → ℂ) :
    CompareOnImage r hρ W L L' ↔
      ∀ l q, OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q →
        Finsupp.linearCombination ℂ L q = Finsupp.linearCombination ℂ L' (q.mapDomain (comparePair r hρ S)) := by
  have hh (q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) :
      (∃ l, OrbitalAgreement (genuineRows r (scaledSample Q) a t ν σ) l q) ↔
        LiftedInvariance r (genuine _) W q :=
    (exists_genuineOrbitalAgreement_iff r μ dt a t ν hu hν σ hσ Q q hW).trans
      (liftedInvariance_genuine_iff r q).symm
  constructor
  · exact fun h l q he => h q ((hh q).mp ⟨l,he⟩)
  · intro h q hq
    obtain ⟨l,he⟩ := (hh q).mpr hq
    exact h l q he
end

variable [Fintype H] [Fintype H'] {z : J → Points (radicands r d)}
  (σ : Row d W → ∀ i, rootCover (radicands r d i)) (Q : Row d W → ℂˣ)
  (κ : H → ∀ i, rootCover (radicands r d i)) (b : Row d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (π : H → J) (hσ : ∀ v, project (genuine _) (σ v) = realPart r v)
  (hκ : ∀ k, project (genuine _) (κ k) = z (π k))
  (σ' : Row d W → ∀ i, (Extension (radicands r d i))ˣ) (Q' : Row d W → ℂˣ)
  (κ' : H' → ∀ i, (Extension (radicands r d i))ˣ) (b' : Row d W →₀ ℂ) (c' : H' → LocalRow d W →₀ ℂ)
  (π' : H' → J) (hσ' : ∀ v, project (classicalTests hρ) (σ' v) = realPart r v)
  (hκ' : ∀ k, project (classicalTests hρ) (κ' k) = z (π' k))

set_option maxHeartbeats 600000 in
include hW hσ hκ hσ' hκ' in
theorem compareOnImage_iff_pureTransfer (a t : I → ℝˣ)
    [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
    [∀ i, MeasurableSpace (Torus (radicands r d i))]
    (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
    (dt : ∀ i, Measure (Torus (radicands r d i))) [∀ i, (dt i).IsHaarMeasure] :
    CompareOnImage r hρ W (liftedExpansion r (genuine _) σ Q κ b c)
      (liftedExpansion r (classicalTests hρ) σ' Q' κ' b' c') ↔
      ∀ y : PureSource I S,
        liftedExpansion r (genuine _) σ Q κ b c (genuineTransfer r μ dt a t y.1, y.2) =
        liftedExpansion r (classicalTests hρ) σ' Q' κ' b' c' (classicalTransfer r μ dt a t hρ y.1, y.2) := by
  rw [liftedExpansion_eq r _ σ Q κ b c π hσ hκ, liftedExpansion_eq r _ σ' Q' κ' b' c' π' hσ' hκ',
    compareOnImage_descend, agreeOnImage_iff_transferredExpansion r hW
      (a := a) (t := t) (μ := μ) (dt := dt), funext_iff]
  apply forall_congr' fun y => ?_
  have hg := congrFun (descendPair_ascendPair r (genuine (radicands r d))) (torusPair r a t μ dt y)
  have ha := congrFun (descendPair_compare r hρ (S := S))
    (ascendPair r (genuine (radicands r d)) (torusPair r a t μ dt y))
  change descendPair r (genuine _) (genuineTransfer r μ dt a t y.1, y.2) = torusPair r a t μ dt y at hg
  change descendPair r (classicalTests hρ) (classicalTransfer r μ dt a t hρ y.1, y.2) =
    descendPair r (genuine _) (genuineTransfer r μ dt a t y.1, y.2) at ha
  simp only [Function.comp_apply, ha, hg]
  rfl

variable [Fintype J] [DecidableEq J] (hz : ∀ j i, (z j i).val.val.im = 0)
  (hinj : Function.Injective z)

include hW hσ hκ hσ' hκ' hz hinj in
theorem compareOnImage_iff :
    CompareOnImage r hρ W (liftedExpansion r (genuine _) σ Q κ b c)
      (liftedExpansion r (classicalTests hρ) σ' Q' κ' b' c') ↔
      (scaleRegularMass (Q * (weight (genuine _) ∘ σ)) b).mapDomain (traceRow r) =
        (scaleRegularMass (Q' * (weight (classicalTests hρ) ∘ σ')) b').mapDomain (traceRow r) ∧
      gather π 1 (scaleLiftMass r (genuine _) κ c) = gather π' 1 (scaleLiftMass r (classicalTests hρ) κ' c') := by
  rw [liftedExpansion_eq r _ σ Q κ b c π hσ hκ, liftedExpansion_eq r _ σ' Q' κ' b' c' π' hσ' hκ',
    compareOnImage_descend, agreeOnImage_iff r hW hz hinj]

omit [Fintype I] [Nonempty I] [Fact (¬ IsSquare d)] in
theorem compare_descended_iff (L L' : PureTorus r d S → ℂ) :
    L = L' ↔ L ∘ descendPair r (genuine _) =
      (L' ∘ descendPair r (classicalTests hρ)) ∘ comparePair r hρ S := by
  rw [Function.comp_assoc, descendPair_compare r hρ (S := S)]
  constructor
  · intro h
    rw [h]
  · intro h
    have he := congrArg (fun f => f ∘ ascendPair r (genuine (radicands r d)) (S := S)) h
    simpa only [Function.comp_assoc, descendPair_ascendPair, Function.comp_id] using he

set_option maxHeartbeats 600000 in
include hW hσ hκ hσ' hκ' hz hinj in
theorem compareOnImage_iff_all (hS : S.Nonempty) :
    CompareOnImage r hρ W (liftedExpansion r (genuine _) σ Q κ b c)
      (liftedExpansion r (classicalTests hρ) σ' Q' κ' b' c') ↔
      liftedExpansion r (genuine _) σ Q κ b c =
        liftedExpansion r (classicalTests hρ) σ' Q' κ' b' c' ∘ comparePair r hρ S := by
  rw [liftedExpansion_eq r _ σ Q κ b c π hσ hκ, liftedExpansion_eq r _ σ' Q' κ' b' c' π' hσ' hκ',
    compareOnImage_descend, agreeOnImage_iff_eq r hW hz hinj (hS := hS)]
  exact compare_descended_iff r hρ _ _

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
