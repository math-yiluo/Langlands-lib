import Langlands.Covering.KazhdanPatterson.KPSectionCoverSmoothing
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # A common spectral subspace for cuspidal cover operators -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped CategoryTheory.MonObj NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke

namespace Langlands.KazhdanPatterson.KPArchRadial
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "E" => D.cocycle.Extension
variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "V" => Lp ℂ 2 ν
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors RepresentationGrowth
local notation "I" => kpTraceCoverIntegral D hOpen hπ σ hν

/-- A closed right-invariant space containing the images of tests with vanishing
translated radical integrals. On each of its closed subspaces, any operator
realizing a smooth test is Hilbert–Schmidt. -/
def HasCoverSmoothing (M : Submodule ℂ V) : Prop :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  IsClosed (M : Set V) ∧ (∀ a, ∀ x ∈ M, kpL2RightAction ν hν a x ∈ M) ∧
    (∀ k : E → ℂ, IsCoverTestFunction (kpCoverProjection D) k →
      (∀ (P : StandardParabolicFamily K (kpLinearScheme K r))
        (j : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
        j.HasZeroRadicalIntegrals k) → ∀ x, I k x ∈ M) ∧
    ∀ (W : Submodule ℂ V) [CompleteSpace W], W ≤ M → ∀ k : E → ℂ,
      IsCoverTestFunction (kpCoverProjection D) k → ∀ T : W →L[ℂ] W,
        (∀ x : W, (T x : V) = I k x) → IsHilbertSchmidt T

include hσ in
theorem exists_coverSmoothing (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] :
    ∃ M, HasCoverSmoothing D hOpen hπ σ hν M := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  letI := isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  obtain ⟨hΔ, hcent⟩ := kpTrace_automorphic_topology D hOpen hπ σ hσ hr hA
  letI : LocallyCompactSpace Δ := hΔ.locallyCompactSpace
  letI : SecondCountableTopology Δ := TopologicalSpace.Subtype.secondCountableTopology (Δ : Set E)
  obtain ⟨vol, hvol, hright, hcompat⟩ := kpTrace_compatible_of_open_center Δ hΔ hcent
    (coverHaarMeasure cov) ν hne hν
  let hs := (isConnectedReductive_generalLinear K (Fin r)).smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hs
  letI := leftQuotient_t2Space Δ hΔ
  letI := hcompat.regular
  letI := kpTrace_openPosMeasure D hOpen hπ σ hν hne
  have hσΔ : (kpCoverRationalLift D σ).range ≤ Δ := by
    rw [range_kpCoverRationalLift]
    exact le_sup_right
  obtain ⟨P, j, hHS⟩ := exists_kpTraceCoverIntegral_hilbertSchmidt (H := V) D hOpen hπ σ hσ hν hr hA hne
  let M := j.cuspidalSmoothingSpace cov Δ vol hΔ hσΔ hcompat
  refine ⟨M,j.cuspidalSmoothingSpace_closed cov Δ hΔ hσΔ vol hcompat,
    j.cuspidalSmoothingSpace_invariant cov Δ hΔ hσΔ vol hcompat,?_,?_⟩
  · intro k hk hz v
    exact j.integral_mem_cuspidalSmoothingSpace cov Δ hΔ hσΔ vol hcompat hs hc hk (hz P j) v
  · intro W hW hw k hk T ht
    let B := W.subtypeL ∘L T ∘L W.orthogonalProjectionOnto
    have hb : IsHilbertSchmidt B := by
      refine hHS k hk B fun x => ⟨W.orthogonalProjectionOnto x,ht _,?_⟩
      exact hw (W.orthogonalProjectionOnto x).property k hk
    have he : W.orthogonalProjectionOnto ∘L (B ∘L W.subtypeL) = T := by
      ext1 x
      simp [B]
    rw [← he]
    exact isHilbertSchmidt_postcomp _ _ (isHilbertSchmidt_precomp B _ hb)

end Langlands.KazhdanPatterson.KPArchRadial
