import Langlands.Covering.KazhdanPatterson.KPTraceChamberBound
import Langlands.Covering.KazhdanPatterson.KPTraceSiegelMajorant
import Langlands.Covering.CentralCoverChamberError
import Langlands.Covering.CentralCoverStandardConstantTermComposition
import Langlands.Covering.CentralCoverIntertwiningTranslateSpan

/-! # Logarithmic decay from split finiteness on the KP quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors

/-- For each standard family one may choose radical lifts so that all maximal
constant terms have finite translation span under the lifted split component. -/
def TraceSplitFinite (f : Q → ℂ) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  ∀ P : StandardParabolicFamily K S, ∃ lifts : CoverStandardRadicalLifts P π σ,
    ∀ α : simpleRelativeRoots P.i P.ν, FiniteDimensional ℂ
      (coverSplitTranslateSpan P π (P.omitSimpleRoot α.val)
        (lifts.constantTerm (P.omitSimpleRoot α.val) (f ∘ q)))

/-- Smooth genuine vectors of uniform moderate growth with split-finite maximal
constant terms satisfy all the logarithmic Siegel bounds. -/
theorem traceSiegelDecay_of_splitFinite :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ (N : ℕ) (f : Q → ℂ), C.TraceSmooth N f →
      (z : Q → ℂ) =ᵐ[ν] f → C.TraceSplitFinite f → C.TraceSiegelDecay f := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin hne z hz N f hf he hsplit T i nu T₀ j hsetup L b Ω hΩ d
  obtain ⟨hf,hsm,hg⟩ := hf
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hσ' := isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ
  have hi : IsLeftInvariantUnder (σ).range (f ∘ q) := by
    rw [range_kpCoverRationalLift C.datum C.rationalLift]
    intro y hy x
    exact congrArg f (LeftCosetSpace.mk_subgroup_mul Δ
      ⟨y, (le_sup_right : C.rationalLift.range ≤ Δ) hy⟩ x)
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (S).X.left)
    infer_instance
  let P := StandardParabolicFamily.ofMaximalSplitTorus
    (isConnectedReductive_generalLinear K (Fin (r+1))) i hsetup.1 nu hsetup.2.1
  let I := simpleRelativeRoots i nu
  let roots : Fintype (simpleRelativeRoots i nu) := (hsetup.1.1.1.finite_simpleRelativeRoots i nu).fintype
  let : Fintype (simpleRelativeRoots P.i P.ν) := roots
  obtain ⟨lifts,hlifts⟩ := hsplit P
  let J (α : I) := P.omitSimpleRoot α.val
  let g (α : I) := lifts.constantTerm (J α) (f ∘ q)
  have hcont (α : I) : Continuous (g α) := by
    apply lifts.continuous_constantTerm (J α) hsm.1
    rintro _ ⟨a,rfl⟩
    exact hi _ ⟨Subgroup.inclusion (WeightedSiegel.parabolicPrincipalSubgroup_le K (Standard.parabolicHom P.i P.ν ∅)) a,rfl⟩
  obtain ⟨a,ha,hoff,hch,hcomp⟩ := P.exists_long_siegelFundamentalRays j hsetup 2
  choose t ht using fun α : I => cov.surjective (positiveMap K S T i T₀ j (a α))
  have hdim (α : I) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun l : ℕ => fun x => g α (t α ^ l * x)))) := by
    have hmem : t α ∈ coverPositiveSplitSubgroup P π (J α) := by
      obtain ⟨v,hv⟩ := hcomp (J α) α (fun h => h.2 rfl)
      exact ⟨v.val,v.property,hv.trans (ht α).symm⟩
    have : FiniteDimensional ℂ (coverSplitTranslateSpan P π (J α) (g α)) := hlifts α
    refine Submodule.finiteDimensional_of_le (S₂ := coverSplitTranslateSpan P π (J α) (g α))
      (Submodule.span_mono ?_)
    rintro _ ⟨l,rfl⟩
    exact ⟨⟨t α ^ l,Subgroup.pow_mem _ hmem l⟩,rfl⟩
  have herr := lifts.chamberPoints_error j hs hc ρ cov hσ' hsetup (Nat.succ_pos r) (f ∘ q) hsm hi
    N (Nat.cast_nonneg _) (fun D => by simpa only [Real.rpow_natCast] using hg D)
  refine P.siegel_bound_of_chamberSum j ρ π cov.isProperMap hsetup (Nat.succ_pos r) hρ
    (f ∘ q) hsm.1 ?_ L b hΩ d
  exact C.traceChamberBound T i nu T₀ j hsetup ν hν hne z hz f hf he a t g
    (fun α => (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [one_mul]; exact ha α))
    (fun α β h => by simp only [hoff α β h,zero_div]) hch ht hcont hdim herr

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- The split finiteness criterion for smoothing on a discrete label. -/
theorem traceLevelSmoothing_of_splitFinite (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → C.TraceSplitFinite f) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  apply C.traceLevelSmoothing_of_siegelDecay hr h1 V D m hv ν hν B d t hne
  intro N z hz f hf he
  have hz' := (kpLabelExtension_range hν C.ε.val B d t (ContinuousLinearMap.id ℂ _) z).2
  let M := kpLabelSpace hν C.ε.val B d t
  change ((M.orthogonalProjectionOnto z : M) : Lp ℂ 2 ν) ∈ kpGenuineL2 ν hν C.ε.val at hz'
  have heq : M.orthogonalProjectionOnto z = ⟨z,hz⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := M) ⟨z,hz⟩
  rw [heq] at hz'
  exact C.traceSiegelDecay_of_splitFinite ν hν hne z hz' N f hf he (hb N z hz f hf he)

end Langlands.KazhdanPatterson.KPTraceCoverData
