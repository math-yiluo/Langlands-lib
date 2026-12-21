import Langlands.Covering.KazhdanPatterson.KPJointLevelSquare
import Langlands.Covering.KazhdanPatterson.KPArchCorrelationSpanProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothProof
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof

/-! # Trace class for smooth kernels from estimates on their finite averages -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals
namespace KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "Y" => kpFiniteAdelicCover D
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
open Langlands.Global.ArchimedeanGL Langlands.Archimedean
open scoped Manifold ContDiff Matrix.Norms.Operator _root_.InnerProductSpace CompactlySupported
local notation "Z" => kpPureArchimedeanSubgroup D
local notation "E" => ArchimedeanMatrix K 2
local notation "I" => 𝓘(ℝ, E)
local notation "p" => kpPureArchimedeanProjection D
local notation "e" => archimedeanGLCoordinates K 2
local notation "cov" => isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj
private local instance : T2Space Z := (kpPureArchimedeanCover K n 2 _ D C.levels C.proj).2.1
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : SecondCountableTopology Z := (kpPureArchimedeanCover K n 2 _ D C.levels C.proj).2.2.1

/-- Pull back the archimedean matrix charts along the covering projection. -/
@[instance_reducible] def jointArchChart : ChartedSpace E Z :=
  (show IsLocalHomeomorph ((e) ∘ (p)) from
    (e).toHomeomorph.isLocalHomeomorph.comp (cov).isLocalHomeomorph).liftedChartedSpace
attribute [local instance] jointArchChart

private local instance : LieGroup I ∞ Z := (kpArchRegularSmooth K n hζ C).choose_spec.1

theorem jointArch_projection_smooth : ContMDiff I I ∞ ((e) ∘ (p)) :=
  ((e).toHomeomorph.isLocalHomeomorph.comp (cov).isLocalHomeomorph).contMDiff_liftedChartedSpace I

local notation "π" => C.pureArchAction hν
local notation "Test" => ManifoldTestFunction I Z

private theorem jointArchContinuous : IsContinuousRepresentation π :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun g => (kpL2RightTranslate ν hν g.val).isometry.lipschitzWith) (C.continuous_pureArchAction hν)

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    [β.IsHaarMeasure]

/-- The estimate needed for each smooth compact factor and each compact open level. -/
def HasSmoothLevelBounds : Prop :=
  ∀ (L : OpenSubgroup Y) (hL : IsCompact (L : Set Y)) (φ : C_c(Z, ℂ)),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ φ → ∀ hφ : Integrable φ β,
    IsHilbertSchmidt (C.jointLevelAverage hν η L hL (C.genuineArchKernel hν β φ hφ))

include hV in
/-- Smoothness and estimates for averaged factors imply trace class on every joint level. -/
theorem genuineLevelTraceClass_of_smooth (h : C.HasSmoothLevelBounds hν η β)
    (f : Z → ℂ) (hf : Integrable f β) (hsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hk : HasCompactSupport f) :
    letI : ∀ v : V, TopologicalSpace ((G) v) := top
    haveI : ∀ v : V, IsTopologicalGroup ((G) v) := tg
    KPGenuineLevelTraceClass («G» := G) hν C.ε.val j₀ (C.outsideLevel V hv) j
      (C.genuineArchKernel hν β f hf) := by
  apply C.genuineLevelTraceClass_of_averages hν V hv hV S η β
  intro L hL
  let Q := (e).toMonoidHom.comp p
  have hloc : IsLocalHomeomorph Q := (e).toHomeomorph.isLocalHomeomorph.comp (cov).isLocalHomeomorph
  have hker : (Q.ker : Set Z).Finite := by
    apply (cov).finite_ker.subset
    intro x hx
    exact MonoidHom.mem_ker.mpr ((e).injective ((MonoidHom.mem_ker.mp hx).trans (map_one e).symm))
  have : β.IsInvInvariant := (kpPureArchimedeanCover K n 2 _ D C.levels C.proj).2.2.2.2 β
  let F : Test := ⟨f,hsm,hk⟩
  have hs := kpArchCorrelationSpan («E» := E) Q hloc ((e).surjective.comp (cov).surjective) hker β F
  let T := integratedManifoldTestAction I π (C.jointArchContinuous hν) β
  have he : C.genuineArchKernel hν β f hf = T F := rfl
  rw [he]
  clear he
  clear_value F
  induction hs using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨s,rfl⟩ := hb
    let φ : C_c(Z, ℂ) := ⟨⟨s.val, s.contMDiff.continuous⟩, s.hasCompactSupport⟩
    have hφ : Integrable φ β := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    apply Submodule.subset_span
    refine ⟨φ,hφ,?_,h L hL φ s.contMDiff hφ⟩
    exact integrated_kpManifoldCorrelation β π (C.jointArchContinuous hν)
      (fun g x y => (kpL2RightTranslate ν hν g.val).inner_map_map x y) s
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

end KPTraceCoverData
end Langlands.KazhdanPatterson
