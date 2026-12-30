import Langlands.Endoscopy.EllipticSL2.RealProductLiftedConorm
import Langlands.Endoscopy.EllipticSL2.RealProductConormSupport

/-! # Comparing genuine and auxiliary conorm expansions for fixed functions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H H' X : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))

/-- Compare every finite sum in a family, keeping its index and its finite tests. -/
def compareSums (T : X → PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)
    (x : X) : PureLift (fun i => realAuxiliaryTests (ρ i)) S →₀ ℂ :=
  (T x).mapDomain (comparePair r hρ S)

theorem descend_compareSums
    (T : X → PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) (x : X) :
    (compareSums r hρ T x).mapDomain (descendPair r (classicalTests hρ)) =
      (T x).mapDomain (descendPair r (genuine _)) := by
  rw [compareSums, ← Finsupp.mapDomain_comp, descendPair_compare]

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [Fintype H']
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J) (π' : H' → J) (hrange : Set.range π = Set.range π')
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (σ : Row d W → ∀ i, rootCover (radicands r d i)) (Q : Row d W → ℂˣ)
  (κ : H → ∀ i, rootCover (radicands r d i))
  (hσ : ∀ v, project (genuine _) (σ v) = realPart r v)
  (hκ : ∀ k, project (genuine _) (κ k) = z (π k))
  (σ' : Row d W → ∀ i, (Extension (radicands r d i))ˣ) (Q' : Row d W → ℂˣ)
  (κ' : H' → ∀ i, (Extension (radicands r d i))ˣ)
  (hσ' : ∀ v, project (classicalTests hρ) (σ' v) = realPart r v)
  (hκ' : ∀ k, project (classicalTests hρ) (κ' k) = z (π' k))
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {T : positiveTwistedCentre τ → PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ}

include hrange hσ hκ hσ' hκ' in
theorem LiftedConorms.iff_compareSums :
    LiftedConorms r hz A π a t μ dt (genuine _) σ Q κ m f g P T ↔
    LiftedConorms r hz A π' a t μ dt (classicalTests hρ) σ' Q' κ' m f g P (compareSums r hρ T) := by
  rw [LiftedConorms.iff_torusConorms r hz A π a t μ dt _ σ Q κ hσ hκ,
    LiftedConorms.iff_torusConorms r hz A π' a t μ dt _ σ' Q' κ' hσ' hκ']
  simp only [descend_compareSums]
  exact torusConorms_iff_of_range_eq π r hz π' A a t μ dt hrange

variable {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))
  (α β : globalSamples r S d W → Pairs (radicands r d))
  (hα : ∀ v, project (genuine _) (roots (α v)) = v.val)
  (hβ : ∀ v, project (genuine _) (roots (β v)) = v.val)
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  (M N : Row d W → ℂˣ)

omit [DecidableEq I] in
include hσ hu hν hα in
theorem liftedAgreement_of_genuineRows {l : PureSource I S →₀ ℂ}
    {q : PureLift (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ}
    (he : OrbitalAgreement (genuineRows r (scaledSample M) a t ν α) l q) :
    LiftedAgreement r (genuine _) a t μ dt σ l q := by
  rw [liftedAgreement_iff r _ a t μ dt σ hσ]
  rw [genuineOrbitalAgreement_iff r μ dt a t ν hu hν α hα M] at he
  exact (liftedAgreement_iff r _ a t μ dt (roots ∘ α ∘ index r) (fun v => hα (index r v)) l q).mp he

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (hc : LiftedConorms r hz A π a t μ dt (genuine _) σ Q κ m f g P T ∨
    LiftedConorms r hz A π' a t μ dt (classicalTests hρ) σ' Q' κ' m f g P (compareSums r hρ T))
  (he : ∀ l, OrbitalAgreement (genuineRows r (scaledSample M) a t ν α) (P l) (T l) ∨
    OrbitalAgreement (auxiliaryRows r (scaledSample N) a t ν β hρ χ θ s) (P l) (compareSums r hρ T l))

include hrange hσ hκ hσ' hκ' hu hν hα hβ hχ hθ hW hc he

set_option maxHeartbeats 600000 in
theorem matchesTranslates_of_comparedRows : MatchesTranslates m f g := by
  have h := hc.elim id (LiftedConorms.iff_compareSums r hρ hz A π π' hrange a t μ dt
    σ Q κ hσ hκ σ' Q' κ' hσ' hκ').mpr
  refine LiftedConorms.matchesTranslates r hz A π a t μ dt _ σ Q κ hσ hκ hW h fun l => ?_
  apply liftedAgreement_of_genuineRows r a t μ dt σ hσ ν hu hν α hα M
  exact (he l).elim id (orbitalAgreement_compare r μ dt a t ν hu hν α hα hρ χ θ s hχ hθ M
    (P l) (T l) β hβ N).mp

open scoped CategoryTheory.MonObj in
theorem averagedMatching_of_comparedRows (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M₀ : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M₀ g f :=
  averaged F hτ hreg M₀ m hf hg (matchesTranslates_of_comparedRows r hρ hz A π π' hrange
    a t «μ» dt σ Q κ hσ hκ σ' Q' κ' hσ' hκ' ν hu hν α β hα hβ χ θ s hχ hθ M N hW hc he)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
