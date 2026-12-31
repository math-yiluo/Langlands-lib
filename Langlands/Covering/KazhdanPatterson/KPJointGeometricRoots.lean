import Langlands.Covering.KazhdanPatterson.KPJointSignedConstant
import Langlands.Covering.KazhdanPatterson.KPJointSignedDiagonal
import Langlands.Covering.KazhdanPatterson.KPJointExceptionalScalar

/-! # Rational root sums for the finite part of the geometric discrepancy -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000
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
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "Y" => LeftQuotient Δ
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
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
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors
open scoped _root_.Topology
attribute [local irreducible] family
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {C V hv α d θ s f u l}
namespace SignedWordPair
variable (P : C.SignedWordPair V hv α d θ s f u l)
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
private local instance : IsAffine (G₀).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G₀).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
    {L : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) L)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "J" => splitQuotientCutoff K hK hρ b
open Langlands.Global.NormOneIdeleClass
private local instance : MeasurableSpace (InfiniteCompletion K p.place) := borel _
private local instance : BorelSpace (InfiniteCompletion K p.place) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
    (mJ : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (jordanCentralizer K) μN)
    [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)]
    (μI : Measure (Ideles K)) [μI.IsHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (ρ : Measure (Adeles K)) [ρ.IsAddHaarMeasure]
local notation "Words" => List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ)
local notation "Z₀" => C.signedPeriodDifference V hv α d θ s (J) f u
local notation "ι" => (QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp (inl C.datum.cocycle)
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)

/-- The difference at an exceptional rational scalar between a trace-zero
elliptic integral and the twisted Jordan Mellin value with coefficient `e`. -/
def exceptionalTerm (e : ℂ) (x : exceptionalScalars p) : ℂ :=
  ordinaryRegularTerm P.linear μN (traceZeroClass x.val) -
    e * jordanMellinValue K μI (jordanIdeleTwist C x.val) (jordanCompactTest C μK P.cover x.val)

/-- A normalized summand on a fixed union of rational parameter spaces. -/
def geometricRootTerm (a j e : ℂ) (x : (Fin 2 → Kˣ) ⊕ (↥(exceptionalScalars p))) : ℂ :=
  jointMomentScale V l * Sum.elim (P.diagonalTerm hK hρ b μK σ ρ a j)
    (P.exceptionalTerm (μN := μN) μI μK e) x

omit [BorelSpace (Ideles K)] [μI.IsHaarMeasure] [μK.IsHaarMeasure] in
theorem exceptionalTerm_hasSum (e : ℂ) :
    HasSum (P.exceptionalTerm (μN := μN) μI μK e)
      ((∑ x ∈ locallyEllipticParameters p P.linear, ordinaryRegularTerm P.linear μN (traceZeroClass x)) -
        e * jordanMellinConstant C μI μK p.place P.cover) := by
  have ha : kpTraceAntiGenuine ι C.ε P.cover := by
    rw [P.pair.2.2.2]
    exact P.pair.2.1.antiGenuine d.T _
  exact (exceptional_elliptic_hasSum p μN P.linear).sub
    ((exceptional_mellin_hasSum C p μI μK he P.cover ha).mul_left e)

omit [BorelSpace (Ideles K)] [μI.IsHaarMeasure] [μK.IsHaarMeasure] [σ.IsAddHaarMeasure]
  [ρ.IsAddHaarMeasure] in
theorem geometricRootTerm_hasSum (a j e : ℂ) :
    HasSum (P.geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a j e)
      (jointMomentScale V l * ((a * P.abelWeightDifference hK hρ b ρ μK + n * j * P.jordanMass μK σ ρ) +
        ((∑ x ∈ locallyEllipticParameters p P.linear, ordinaryRegularTerm P.linear μN (traceZeroClass x)) -
          e * jordanMellinConstant C μI μK p.place P.cover))) := by
  unfold geometricRootTerm
  apply HasSum.mul_left
  exact HasSum.sum (P.diagonalTerm_hasSum hK hρ b μK σ ρ a j) (P.exceptionalTerm_hasSum (μN := μN) μI μK e)

omit [BorelSpace (Ideles K)] [μI.IsHaarMeasure] [μK.IsHaarMeasure] [σ.IsAddHaarMeasure]
  [ρ.IsAddHaarMeasure] in
theorem geometricRootTerm_nonexceptional (h : n ≠ 2 ∨ ¬ p.place.IsReal) (a j e : ℂ) :
    (∑' x, P.geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a j e x) =
      jointMomentScale V l * ∑' t, P.diagonalTerm hK hρ b μK σ ρ a j t := by
  have hi : IsEmpty (↥(exceptionalScalars p)) := by
    rw [exceptionalScalars_empty p hζ he h]
    infer_instance
  exact (HasSum.sum (f := P.geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a j e)
    ((P.diagonalTerm_hasSum hK hρ b μK σ ρ a j).mul_left (jointMomentScale V l))
    hasSum_empty).tsum_eq.trans (by rw [add_zero,(P.diagonalTerm_hasSum hK hρ b μK σ ρ a j).tsum_eq])

variable [α.IsHaarMeasure]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (hd : ∀ v, HasRadialModel (d.T v)) (hu : d.D.HasUnitaryTriangles)
    {R : Set (Adeles K)} (hR : IsAddFundamentalDomain (principalAdeles K) R ρ) (hvol : ρ R = 1)
    (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) L)
    (ht : ∀ v, MatchesSplitScalar (d.T v)) (hc : ∀ v, MatchesCenter (d.T v))
include hν mJ h hd hu hR hvol hmax ht hc

/-- The three coefficients are fixed before the word and its two tests are
chosen. They give the full geometric correction and a spectral criterion. -/
theorem exists_geometricRootSum :
    ∃ a j e : ℂ,
      (∀ (l : Words) (Q : C.SignedWordPair V hv α d θ s f u l),
        HasSum (Q.geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a j e) (Q.geometricConstant m hK hρ b)) ∧
      ∀ A : ∀ l, C.SignedWordPair V hv α d θ s f u l,
        SpectralAsymptotic V 0 (Z₀) ↔ SpectralCorrection V (fun l =>
          ∑' x, (A l).geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a j e x) := by
  obtain ⟨c,e,hc'⟩ := exists_geometricConstant (V := V) (hv := hv) (f := f) (u := u)
    (α := α) (d := d) (θ := θ) (s := s) m hK hρ b hν mJ μI μK σ ρ h hd hu hR hvol hmax ht hc
  obtain ⟨r,_,hr⟩ := semisimple_abel (V := V) (hv := hv) (f := f) (u := u)
    (α := α) (d := d) (θ := θ) (s := s) m hK hρ hmax b ρ μK σ h hν ht hc
  let a := -(c₀ / (2 * n)) * (r : ℂ)
  have H (l : Words) (Q : C.SignedWordPair V hv α d θ s f u l) :
      HasSum (Q.geometricRootTerm (μN := μN) hK hρ b μI μK σ ρ a (c / n) (n * e))
        (Q.geometricConstant m hK hρ b) := by
    rw [(hc' l Q).2, (hr l Q).2]
    convert Q.geometricRootTerm_hasSum (μN := μN) hK hρ b μI μK σ ρ a (c / n) (n * e) using 1
    rw [mul_div_cancel₀ c (by exact_mod_cast NeZero.ne n : (n : ℂ) ≠ 0)]
    unfold a
    ring
  refine ⟨a,c / n,n * e,H,fun A => ?_⟩
  simp_rw [fun l => (H l (A l)).tsum_eq]
  exact spectralAsymptotic_iff m hK hρ b hν mJ μI μK σ ρ h hd hu hR hvol hmax ht hc A

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
