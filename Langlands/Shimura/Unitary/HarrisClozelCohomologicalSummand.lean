import Langlands.Shimura.Unitary.HarrisClozelInfiniteCoefficient
import Langlands.Shimura.Unitary.HarrisClozelSignatureTests
import Langlands.Shimura.Unitary.HarrisClozelArchimedeanOccurrence

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula

variable {t : Finset (Global.FinitePlace ℚ)}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]

local notation "G₀" => D.rationalUnitaryGroupScheme
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (R : TraceSpectrum hG₀ K hK mU νinf t)
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.ClassFieldTheory.Global Langlands.Algebra
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals Filter
open scoped TensorProduct CompactlySupported
variable
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement (r + 1) (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup (r + 1)))
  (μU : Measure (noncompactInvolution (r + 1)).unitary)
  (ν : Jdef → Measure (compactInvolution (r + 1)).unitary)
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]

variable {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ξK : Representation ℂ Gℝ V₂}
  {ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V₂}
  {κ : (E →+* ℝ) → Fin (r + 1) → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
  [MeasurableSpace Gℝ] [BorelSpace Gℝ]

open Langlands.Analysis Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
local notation "e" => D.unitaryInfiniteChartContinuousEquiv C
local notation "mR" => harrisUnitaryProductHaar (d := C.distinguished) μU (harrisCompactPlaceHaar ν)

/-- The measure on the infinite adelic unitary group obtained from the measures
in the signature tests. -/
def signatureInfiniteHaar : Measure (InfiniteAdelicGroupPoints ℚ G₀) :=
  Measure.map (e).symm mR

theorem signatureInfiniteHaar_isHaar : (signatureInfiniteHaar C μU ν).IsHaarMeasure := by
  have := isHaarMeasure_harrisCompactPlaceHaar ν
  have := isHaarMeasure_harrisUnitaryProductHaar (d := C.distinguished) μU (harrisCompactPlaceHaar ν)
  exact (e).symm.isHaarMeasure_map mR

variable {R} (Y : SpectrumTest R) (j : R.parts)

omit [μU.IsHaarMeasure] [∀ i, (ν i).IsHaarMeasure] [BorelSpace Kc]
  [BorelSpace Gℝ] [MeasurableSpace Gℝ] in
theorem signatureUnitary_infinite (hi : infiniteProductTest ℚ
    (signatureUnitaryTests D C tests (fun q => Y.fin q)) = Y.inf) (g : Gℝ) :
    Y.inf ((e).symm g) = tests.unitaryTest g := by
  rw [← hi]
  unfold infiniteProductTest
  rw [show (Finset.univ : Finset (Global.InfinitePlace ℚ)) = {Rat.infinitePlace} by
    ext w
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim _ _)),
    Finset.prod_singleton]
  change tests.unitaryTest (e ((e).symm g)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

private theorem transportTrace {X Y' V : Type} [Group X] [MeasurableSpace X] [Group Y'] [MeasurableSpace Y']
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {mX : Measure X} {m : Measure Y'} (u : X →* Y') (hu : MeasurableEmbedding u)
    (hm : m = mX.map u) (σ : Y' →* (V →L[ℂ] V)) (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (ha : ∀ x, AEStronglyMeasurable (fun g => σ g x) m) (f : Y' → ℂ) (hf : Integrable f m)
    (b : X → ℂ) (hb : ∀ g, f (u g) = b g)
    (hc : IsTraceClass (integratedIsometricAction m σ hn ha f hf)) :
    ClozelRealPlace.HasTrace (σ.comp u) mX b 1
      (operatorTrace (integratedIsometricAction m σ hn ha f hf)) := by
  refine ⟨_, hc, rfl, fun x => ?_⟩
  have hfx := isometricActionIntegrand_integrable m σ hn ha f hf x
  rw [integratedIsometricAction_apply, show b = f ∘ u from (funext hb).symm]
  rw [hm] at hfx ⊢
  exact ⟨hu.integrable_map_iff.mp hfx, hu.integral_map (fun g => f g • σ g x)⟩

variable [νinf.IsHaarMeasure] (hCST : CentralSplitTorusCharacterStatement.{0})

section General
open _root_.CategoryTheory _root_.AlgebraicGeometry
variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace k, TotallyDisconnectedSpace (PlaceGroupPoints k G (.inr v))]
  {hG : IsConnectedReductive G}
  {U : ∀ v : Global.FinitePlace k, OpenSubgroup (PlaceGroupPoints k G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints k G (.inr v)))}
  {μp : ∀ v : Global.FinitePlace k, Measure (PlaceGroupPoints k G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints k G)}
  [μinf.IsHaarMeasure] {S : Finset (Global.FinitePlace k)} {B : TraceSpectrum hG U hU μp μinf S}

/-- Read a nonzero untwisted coefficient as a trace in any continuous chart
with compatible infinite test and measure. -/
theorem SpectrumTest.exists_chartTrace (X : SpectrumTest B) (i : B.parts) [CompleteSpace i.val]
    {M : Type} [Group M] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (u : M ≃ₜ* InfiniteAdelicGroupPoints k G) (m : Measure M) (hm : μinf = m.map u)
    (b : M → ℂ) (hb : ∀ g, X.inf (u g) = b g)
    (he : X.twist = ContinuousLinearMap.id ℂ _) (ht : X.TraceClass) (hj : X.coeff i ≠ 0) :
    ∃ z : ℂ, ClozelRealPlace.HasTrace ((B.factor i).σ.comp u.toMonoidHom) m b 1 z ∧ z ≠ 0 := by
  let Z := B.factor i
  have hc := X.infiniteOperator_traceClass i he ht hj
  have hz := X.infiniteTrace_ne_zero i he ht hj hc
  exact ⟨_, transportTrace (mX := m) u.toMonoidHom u.toHomeomorph.measurableEmbedding hm
    Z.σ Z.norm_σ Z.measurable_σ X.inf X.int_inf b hb hc, hz⟩

end General

private theorem signatureTrace [CompleteSpace j.val]
    (hν : νinf = signatureInfiniteHaar C μU ν)
    (hi : infiniteProductTest ℚ (signatureUnitaryTests D C tests (fun q => Y.fin q)) = Y.inf)
    (he : Y.twist = ContinuousLinearMap.id ℂ _) (ht : Y.TraceClass) (hj : Y.coeff j ≠ 0) :
    ∃ z : ℂ, ClozelRealPlace.HasTrace (D.harrisUnitaryArchimedeanAction C (R.factor j).σ)
      mR tests.unitaryTest 1 z ∧ z ≠ 0 := by
  exact Y.exists_chartTrace j (e).symm mR hν tests.unitaryTest
    (signatureUnitary_infinite C μG μU ν tests Y hi) he ht hj

private theorem isometry_nonzero {X Y' : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] (hX : Nontrivial X) (J : X →ₗᵢ[ℂ] Y') :
    J.toContinuousLinearMap ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  intro h
  apply hx
  apply J.injective
  rw [map_zero]
  exact DFunLike.congr_fun h x

/-- A nonzero coefficient at the signature test gives a cohomological module
inside the very summand with that coefficient. -/
theorem exists_cohomology_of_signatureCoefficient
    (hd : D.IsDivision) (hn : 1 < r + 1) (hirrξ : IsIrreducibleLieRepresentation ξ)
    (hν : νinf = signatureInfiniteHaar C μU ν)
    (hi : infiniteProductTest ℚ (signatureUnitaryTests D C tests (fun q => Y.fin q)) = Y.inf)
    (he : Y.twist = ContinuousLinearMap.id ℂ _) (ht : Y.TraceClass) (hj : Y.coeff j ≠ 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished) V)
      (π : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (emb : V →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
      (harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
      IsIrreducibleGKModule ρ π ∧
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ (R.subrep hCST j) ρ π emb ∧
      ∃ i : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i) := by
  have := (R.irr j).2.1.completeSpace_coe
  let Z := R.factor j
  obtain ⟨z, htrace, hz⟩ := signatureTrace C μG μU ν tests Y j hν hi he ht hj
  obtain ⟨J, hJT, hJ⟩ := Z.embedding_σ
  have hJ₀ := isometry_nonzero Z.irreducible_σ.1 J
  obtain ⟨π, h1, h2, h3, i, -, h4⟩ :=
    D.exists_harrisUnitaryArchimedeanCohomology_of_hasTrace C Z.σ (R.subrep hCST j)
      J.toContinuousLinearMap hJ hn hd Z.continuous_σ
      (fun g => RestrictedTensor.inner_map_map_of_norm (Z.σ g) (Z.norm_σ g)) Z.irreducible_σ
      hJ₀ hJT tests hirrξ htrace hz
  exact ⟨_, _, _, _, π, _, h1, h2, h3, i, h4⟩

end Langlands.Shimura.HarrisClozel
