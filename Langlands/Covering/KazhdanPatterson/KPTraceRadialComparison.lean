import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCompressions
import Langlands.Covering.KazhdanPatterson.KPTraceProductRatio
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonReduction
import Langlands.Covering.KazhdanPatterson.KPTraceRadialPowers
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer
import Langlands.Covering.KazhdanPatterson.KPRadialProductReduction

/-! # Radial product comparison with an explicit ratio of trace multipliers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
variable {S₀ : Finset (Global.FinitePlace K)}
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
open GeneralLinear.Iwasawa (IsUniformizingElement)
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

open Langlands.Covering.GenuineAutomorphic Langlands.UnitaryOccurrence
open scoped KPTracePlace Matrix.Norms.Operator
open KPArchRadial
open private centre_lc from Langlands.Covering.KazhdanPatterson.KPTraceComparisonReduction
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
local notation "∞K" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear (r+1) ℂ
variable [CompactSpace (AdeleQuotient K)]

/-- At the distinguished place only the spherical fixed vector is needed. -/
theorem exists_productCharacters (d : ∀ v : S₀, C.Component v.val) (k : S₀)
    (S : KPLinearIndex K r) (hinf : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hs : ∀ v, (v ∉ S₀ ∨ v = k.val) → ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v z φ = φ)
    (ht : ∀ v : S₀, v ≠ k → ∃ t, C.RealizedTwist S.val (kpTraceCompletion v.val) (d v) t) :
    letI := C.topology
    ∃ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
      S.val.HasCentralCharacter χ ∧ Compat χ Ω := by
  let := C.topology
  let A := S₀.erase k.val
  let i : ↥A → ↥S₀ := fun v => ⟨v.val,(Finset.mem_erase.mp v.property).2⟩
  have hi (v : A) : i v ≠ k := fun h => (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val h)
  choose t ht' using fun v : A => ht (i v) (hi v)
  choose ω hω using fun v : A => (ht' v).2.2.2.2.2
  have hs' (v : Global.FinitePlace K) (hv : v ∉ A) := hs v (or_iff_not_imp_right.mpr
    fun hne hv' => hv (Finset.mem_erase.mpr ⟨hne,hv'⟩))
  exact C.exists_sourceCharacters (S₀ := A) S hinf hs' kpTraceCompletion
    (fun v => (t v).τ.representation) ω
    (fun v => ⟨(ht' v).2.1,(ht' v).2.2.2.2.1,(hω v).1⟩) (fun v => (hω v).2.1)

variable [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]

/-- Compare the fixed and free tests with one common nonzero multiplier. -/
def ScaledRadialProduct (μC : Measure G) [μC.IsHaarMeasure] : Prop :=
  ∀ (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
    (q : Bool → ↥S₀), Function.Injective q → ∀ (k : S₀),
    (∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1) →
    ∀ y : ∀ v : S₀, (C.tracePlace (d v)).Test,
    (∀ j, (C.tracePlace (d (q j))).IntegralPair (y (q j))) →
    ∀ (S : KPLinearIndex K r) (R₀ : ∞K → ℝ) (g : ℕ → SmoothCompactKernel K (r+1)),
    (∀ j x, (g j).val.val x = archLinearPower μC n R₀ j x) →
    operatorTrace (kpLinearInfiniteOperator S (g 0)) ≠ 0 →
    IsCuspidalRealizationSphericalAtInfinity S.val →
    (∀ v, (v ∉ S₀ ∨ v = k.val) → ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v z φ = φ) →
    (∀ v : S₀, v ≠ k → ∃ t, C.RealizedTwist S.val (kpTraceCompletion v.val) (d v) t) →
    ∃ z : ℂ, z ≠ 0 ∧ KPTracePlace.ScaledProductComparison (fun v => C.tracePlace (d v))
      (fun v => C.modelWeight S (d v)) (Set.range q) y k z


theorem scaledRadialProduct (hr : 0 < r) (μC : Measure G) [μC.IsHaarMeasure] : C.ScaledRadialProduct μC := by
  intro S₀ d q hq k hn y hy S R₀ g hg htr hinf hs₀ htw
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  obtain ⟨χ,Ω,hχ,hΩ⟩ := C.exists_productCharacters d k S hinf hs₀ htw
  have hs := fun v hv => hs₀ v (Or.inl hv)
  obtain ⟨δ,hδ,hδn,hfin⟩ := kpTraceCoverMeasure C (Nat.succ_pos r)
  obtain ⟨ht₂,_,_,hb₁,_,hb₃,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : LocallyCompactSpace (Subgroup.center H) := centre_lc
  let : LocallyCompactSpace (Subgroup.center M) := centre_lc
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hδ₀,hδ₀'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨μG,hμG,hμG',hmap⟩ := C.exists_projectionMeasure (μG₀)
  let : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center ((L) w)) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (B w) := fun _ => borel _
  let : ∀ w : V, BorelSpace (B w) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (Subgroup.center (B w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center (B w)) := fun _ => ⟨rfl⟩
  let α : Measure ℝ≥0ˣ := Measure.haar
  let ν : Measure (Subgroup.center H) := Measure.haar
  let ρ : Measure (Subgroup.center M) := Measure.haar
  obtain ⟨m,p,b,t,hm,hp,hb,ht,hreal⟩ := C.exists_realizesRestrictedTensor α ν ρ
  have hsplit := centralIdeleCharacter_positive_of_splitCentre hχ S.property
  obtain ⟨ψ,h⟩ := hreal χ Ω hΩ hsplit
  let : Fintype ↥(kpArchimedeanPlaces K) := (Set.finite_range Sum.inr).fintype
  let : MeasurableSpace (R) := borel _
  let : BorelSpace (R) := ⟨rfl⟩
  let μᵥ : ∀ w : V, Measure (B w) := fun _ => Measure.haar
  have : ∀ w, (μᵥ w).IsHaarMeasure := fun w => by unfold μᵥ; infer_instance
  obtain ⟨w,z,hw⟩ := C.exists_cutoffs (Nat.succ_ne_zero r) δ hδ hδn hfin
  have hpair := h
  unfold RealizesRestrictedTensor at hpair
  obtain ⟨T₀,δ₀,hΔ⟩ := hpair.exists_correctedPlaces C hχ hn hs
  obtain ⟨a,e,β,hsc⟩ := C.productScalings S₀ d h hsplit (Set.range q) y (by
    rintro _ ⟨j,rfl⟩
    exact hy j)
  have ha := hsc.assemble C S₀ d h hχ hs q hq y hΔ hy μC R₀ g hg k
  obtain ⟨x,hx,hpow⟩ := radialPowers (K := K) (r := r) μC n
  obtain ⟨hpw,hsym⟩ := hpow R₀ g hg S (fun he => htr (by rw [he,operatorTrace_zero]))
  obtain ⟨γ₀,u,hγ₀,hu⟩ := C.radialCoverPowers μC R₀ β hsc.2.2.1
  obtain ⟨l,hl,hlinear⟩ : ∃ l, l ≠ 0 ∧ C.ProductLinearWeight S₀ d α ν b w m a S χ l :=
    ⟨_,C.productLinearWeight S₀ d α ν b hb w hw.1 m a hsc.1 S χ hχ hs k htw⟩
  obtain ⟨s,hne,hcover⟩ := C.correctedCoverWeight S₀ d hpair ht hw μG γ₀ e hsc.2.1 hΔ
  obtain ⟨𝓑,hi,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
    (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
  let W₀ := {v // v ∉ S₀}
  have hv (v : W₀) : (Sum.inl v.val : V) ∈ tame := hn v.val v.property
  let G₀ := fun v : W₀ => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension
  let S₁ := fun v : W₀ => C.tameSplit v.val (hv v)
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (S₁ v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (S₁ v).isTopologicalGroup
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K v.val).Completion (r+1)
    exact (S₁ v).locallyCompactSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  let μt : ∀ v, Measure (G₀ v) := fun _ => Measure.haar
  have : ∀ v, (μt v).IsHaarMeasure := fun _ => by unfold μt; infer_instance
  have hgen (v : W₀) : ∃ ϖ : (HeightOneSpectrum.adicAbv K v.val).Completionˣ,
      IsUniformizingElement (ValuativeRel.valuation _) ϖ ∧
      HasKPStandardGenerators (HeightOneSpectrum.adicAbv K v.val).Completion r ϖ := by
    have : CharZero (HeightOneSpectrum.adicAbv K v.val).Completion :=
      charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K v.val).Completion).injective
    exact exists_kpStandardGenerators _ r
  choose ϖ hϖ _hgen using hgen
  have hcomp := ha.compressions C d hpair μᵥ S hs kpSphericalOrbitalTransfer (Nat.succ_le_succ hr)
    hΔ hw hlinear hδ hδn hmap hcover μt ϖ hϖ hi ho hd
  refine ⟨s * (u : ℂ) / (l * (x : ℂ)),div_ne_zero
    (mul_ne_zero hne (Complex.ofReal_ne_zero.mpr (hu.pos C).ne'))
    (mul_ne_zero hl (Complex.ofReal_ne_zero.mpr hx.ne')),?_⟩
  exact hcomp.scaled C _ _ _ _ _ _ _ _ _ _ _ hpw hsym hu hl

end KPTraceCoverData
end Langlands.KazhdanPatterson
