import Langlands.Covering.KazhdanPatterson.KPJointCoordinateBound
import Langlands.Covering.KazhdanPatterson.KPJointJordanMatrixBound
import Langlands.Covering.KazhdanPatterson.KPJointJordanCover
import Langlands.Covering.KazhdanPatterson.KPJointSignedWordPair

/-! # Uniform additive variation of the signed covering Jordan test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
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
variable (V : Finset (FinitePlace K))
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (α : Measure ℝ≥0ˣ)
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.Global.AdelicGroupPoints
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
local notation "N" => AdelicGL.determinantNormOne K 2
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
  (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
open scoped Matrix.Norms.Operator Manifold ContDiff _root_.Topology
open Langlands.Global.ArchimedeanGL
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "π" => kpNumberFieldAdelicProjection D
local notation "e₀" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)
local notation "Q" => jordanArchMatrix K
local notation "a₀" => signedJointSource p θ s
local notation "ul" => C.jointTameTest hv (tameLetters l) (kpJointFiniteCover C V u)
local notation "Z" => kpPureArchimedeanSubgroup D
local notation "q" => (archimedeanGLCoordinates K 2) ∘ (kpPureArchimedeanProjection D)

/-- The archimedean matrix of the norm-one representative on the split quotient. -/
def coverArchMatrix (x : M) : ArchimedeanMatrix K 2 := Q (π ((e₀).symm (1,x)))

omit [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
theorem coverArchMatrix_jordan (a : Kˣ) (z : Adeles K × (↥(jordanCompact K))) :
    C.coverArchMatrix (jordanCoverOrbit C a z) = Q (jordanAdeleOrbit K a z).val :=
  congrArg (Q) (projection_jordanCoverRepresentative C a z)

variable {C V hv α d θ s f u l}
namespace SignedWordPair
variable (P : C.SignedWordPair V hv α d θ s f u l)
  (hd : ∀ v, HasRadialModel (d.T v))
include hd

include P in
private theorem full_bound :
    LocallyLipschitzIn ((Q).comp π) (kpJointFullCoverTest d.T a₀ ul) := by
  have hp : Continuous (q) := (archimedeanGLCoordinates K 2).continuous.comp
    (isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj).isLocalHomeomorph.continuous
  have ha : LocallyLipschitzIn (fun z : Z => (q z).val) (d.kernel θ s) :=
    locallyLipschitzIn_units hp (d.smoothMixedModel θ s hd)
  have hfin := (P.units.tensors P.pair.2.1 P.schwartz).2.1
  refine (P.pair.2.1.cover_factors d.T a₀).locallyLipschitzIn ?_ ha hfin
  intro z y
  exact congrArg (fun g => (archimedeanGLCoordinates K 2 g).val)
    (congrArg Prod.fst (coverProduct_split D z y))

variable [α.IsHaarMeasure] (ht : ∀ v, MatchesSplitScalar (d.T v))
include ht

theorem cover_bound : LocallyLipschitzIn C.coverArchMatrix P.cover := by
  have ha := signedJointSource_spherical p θ s
  have hfull := (P.units.full d.T P.pair.2.1 P.schwartz ha.1 ha.2.1).2
  have hp : Continuous ((Q).comp π) := (continuous_jordanArchMatrix K).comp
    (adelicProjection_cover D C.levels C.proj).isLocalHomeomorph.continuous
  rw [P.pair.2.2.2,← P.pair.2.1.fullCoverTest_normalized α a₀ ht]
  exact (P.full_bound hd).normalizedSplit e₀ α hp hfull.1 hfull.2 (n : ℂ)

private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

/-- Small adèlic translations are controlled by the largest archimedean increment,
uniformly in the shear and the compact conjugator. -/
theorem coverJordan_translation (a : Kˣ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ b : Adeles K in 𝓝 0, ∀ R : ℝ, 0 ≤ R →
      (∀ w : NumberField.InfinitePlace K, ‖b.1 w‖ ≤ R) → ∀ y k,
        ‖coverJordanAdeleTest C P.cover a (y-b,k) - coverJordanAdeleTest C P.cover a (y,k)‖ ≤ L * R := by
  have hq := (P.cover_bound hd ht).comp (continuous_jordanCoverOrbit C a)
  obtain ⟨L,hL,hl⟩ := hq.translation (coverJordanAdeleTest_continuous_compact C P.cover a).2
  obtain ⟨B,hB,hb⟩ := jordanArchMatrix_bound K a
  refine ⟨L*B,mul_nonneg hL hB,?_⟩
  filter_upwards [hl] with b ht' R hr hbr y k
  refine (ht' y k).trans ?_
  simp only [Function.comp_apply,coverArchMatrix_jordan,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb b R hr hbr y k) hL

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
