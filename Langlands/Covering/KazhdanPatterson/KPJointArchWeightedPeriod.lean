import Langlands.Covering.KazhdanPatterson.KPJointArchAbelTest
import Langlands.Covering.KazhdanPatterson.KPJointPlaceDiagonal

/-! # Periodizing the distinguished infinite-place contribution -/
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
    {L : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) L)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
private local instance : MeasurableSpace (InfiniteCompletion K p.place) := borel _
private local instance : BorelSpace (InfiniteCompletion K p.place) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
variable (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (ρ : Measure (Adeles K)) [ρ.IsAddHaarMeasure]
local notation "R" => rationalDiagonal K
local notation "Λ" => jordanPrimitiveMass μK p.place σ ρ
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : T2Space (↥(jordanCompact K)) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : SecondCountableTopology (↥(jordanCompact K)) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (↥(jordanCompact K)) :=
  inferInstanceAs (BorelSpace {x : N // x ∈ jordanCompact K})
local notation "X" => Adeles K × (↥(jordanCompact K))
local notation "T" => Fin 2 → Kˣ
local notation "Z" => ordinaryDiagonal K
local notation "A" => placeAbelIntegral K hK hρ b (ρ.prod μK)
local notation "v₀" => (Sum.inl p.place : Global.Place K)
private local instance : CompactSpace (↥(jordanCompact K)) :=
  isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
private local instance : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
local notation "B₀" => Metric.ball (0 : InfiniteCompletion K p.place) 1
local notation "c₀" => ((σ.real (B₀) : ℝ) : ℂ)
local notation "J" => archTorusWeight K p.place hK hρ b
local notation "D₀" => archAbelDifference p.place ρ hK hρ b μK C P.linear P.cover
local notation "E" => placeDiagonalValue (p := p) hK hρ b μK σ ρ
local notation "G" => P.placeDiagonalTerm hK hρ b μK σ ρ
local notation "Γ" => Subgroup.subgroupOf (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K)
local notation "π" => leftQuotientMap Γ

/-- The contribution of the distinguished infinite place in the normalization
of the split integral. -/
def archWeightedPeriod : ℂ := splitPeriodization K (D₀) (π 1)

omit [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] in
theorem placeDiagonalValue_arch (a j : ℂ) (haj : a = -j * c₀) (t : T) {g : X → ℂ}
    (h : ¬Function.Injective t → Continuous g ∧ HasCompactSupport g ∧
      JordanArchCancellation K p.place σ g) :
    E a j t g v₀ = a * ∫ x, J (R t) x * g x ∂ρ.prod μK := by
  unfold placeDiagonalValue
  by_cases ht : Function.Injective t
  · rw [dite_eq_left ht,integral_archTorusWeight_regular K p.place ρ σ hK hρ b μK ⟨t,ht⟩ g]
  obtain ⟨hg,hc,hh⟩ := h ht
  have he := integral_archTorusWeight_scalar K p.place ρ σ hK hρ b μK ht hg hc hh
  rw [Complex.real_smul] at he
  rw [dite_eq_right ht,ite_eq_left rfl,haj,mul_assoc,he,neg_mul_neg]

variable [IsLocallyFiniteMeasure α]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (hd : HasRadialModel (d.T p.place)) (hu : d.D.HasUnitaryTriangles)
include h hd hu

/-- At a scalar power, cancellation applies to the covering kernel even
when its two root entries differ. -/
theorem placeDiagonalTerm_arch (a j : ℂ) (haj : a = -j * c₀) (t : T) :
    G a j t v₀ = a * D₀ (R t) := by
  have h₀ : ¬Function.Injective t → Continuous (splitAbelKernel K P.linear (R t)) ∧
      HasCompactSupport (splitAbelKernel K P.linear (R t)) ∧
      JordanArchCancellation K p.place σ (splitAbelKernel K P.linear (R t)) := by
    intro ht
    have he : splitAbelKernel K P.linear (R t) = ordinaryJordanAdeleTest K P.linear (t 0) := by
      conv_lhs => rw [(pair_constant_iff t).mp ht,splitAbelKernel_scalar]
    rw [he]
    obtain ⟨h₁,h₂⟩ := ordinaryJordanAdeleTest_continuous_compact K P.linear (t 0)
    exact ⟨h₁,h₂,P.linear_jordanCancellation σ h (t 0)⟩
  have h₁ : ¬Function.Injective (t ^ n) → Continuous (splitCoverAbelKernel C P.cover (R t)) ∧
      HasCompactSupport (splitCoverAbelKernel C P.cover (R t)) ∧
      JordanArchCancellation K p.place σ (splitCoverAbelKernel C P.cover (R t)) := by
    intro ht
    have he : splitCoverAbelKernel C P.cover (R t) = coverJordanAdeleTest C P.cover (t 0 ^ n) := by
      funext x
      exact splitCoverAbelKernel_scalar C P.cover ((pair_constant_iff (t ^ n)).mp ht) x
    rw [he]
    obtain ⟨h₂,h₃⟩ := coverJordanAdeleTest_continuous_compact C P.cover (t 0 ^ n)
    exact ⟨h₂,h₃,P.cover_jordanCancellation σ h hd hu (t 0 ^ n)
      ⟨infiniteIdeleProjection K p.place (diagonalUnits K (t 0)),by rw [map_pow,map_pow]⟩⟩
  rw [placeDiagonalTerm,placeDiagonalValue_arch hK hρ b μK σ ρ a j haj t h₀,
    placeDiagonalValue_arch hK hρ b μK σ ρ a j haj (t ^ n) h₁,archAbelDifference_rational]
  ring

theorem tsum_placeDiagonalTerm_arch (a j : ℂ) (haj : a = -j * c₀) :
    (∑' t, G a j t v₀) = a * P.archWeightedPeriod hK hρ b μK ρ := by
  rw [archWeightedPeriod,splitPeriodization_mk,← tsum_mul_left]
  exact tsum_congr fun t => by rw [mul_one,P.placeDiagonalTerm_arch hK hρ b μK σ ρ h hd hu a j haj]

variable (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) L)
include hmax in
/-- Keep any mismatch of the two measure normalizations explicit. The
remaining places use only the regular coefficient. -/
theorem abelJordan_eq_archWeightedPeriod (a j : ℂ) :
    a * P.abelWeightDifference hK hρ b ρ μK + n * j * P.jordanMass μK σ ρ =
      a * P.archWeightedPeriod hK hρ b μK ρ +
        (∑' v, if v = v₀ then 0 else ∑' t, G a 0 t v) +
        n * (j + a / c₀) * P.jordanMass μK σ ρ := by
  let k := -(a / c₀)
  have hk : a = -k * c₀ := by
    have hc : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (jordan_ball_volume_pos K p.place σ).ne'
    rw [show -k = a / c₀ from neg_neg _,div_mul_cancel₀ a hc]
  have hfin := P.placeDiagonalTerm_finite hK hρ b μK σ ρ hmax a k
  have hs : Summable (Function.uncurry (G a k)) := summable_of_hasFiniteSupport hfin
  have hsum := P.tsum_placeDiagonalTerm hK hρ b μK σ ρ hmax a k
  have hs' : Summable (fun v => ∑' t, G a k t v) := hs.prod_symm.prod
  rw [hs'.tsum_eq_add_tsum_ite v₀,P.tsum_placeDiagonalTerm_arch hK hρ b μK σ ρ h hd hu a k hk] at hsum
  have he (v : Global.Place K) : (if v = v₀ then 0 else ∑' t, G a k t v) =
      if v = v₀ then 0 else ∑' t, G a 0 t v := by
    by_cases hv' : v = v₀
    · simp [hv']
    simp [placeDiagonalTerm,placeDiagonalValue,hv']
  simp_rw [he] at hsum
  rw [hsum]
  unfold k
  ring

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
