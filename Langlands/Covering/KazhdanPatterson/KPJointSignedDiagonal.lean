import Langlands.Covering.KazhdanPatterson.KPJointSignedWeight
import Langlands.Covering.KazhdanPatterson.KPJointSignedMellin
import Langlands.Covering.KazhdanPatterson.KPJointJordanRoots

/-! # The split and Jordan terms as one sum over ordered diagonals -/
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
local notation "ι" => (QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp (inl C.datum.cocycle)
local notation "R₀" => splitPairsOver (ordinaryClasses K P.linear)
local notation "R₁" => splitPowerPairsOver n (coveringClasses C P.cover)

/-- Apply a weighted integral at a regular diagonal and an additive primitive
at a scalar diagonal, with independent complex coefficients. -/
def diagonalValue (a j : ℂ) (t : Fin 2 → Kˣ) (g : Adeles K × (↥(jordanCompact K)) → ℂ) : ℂ :=
  if ht : Function.Injective t then
    a * ∫ x, (splitOrbitWeight K hK hρ b (splitAbelOrbit K ⟨t,ht⟩ x) : ℂ) * g x ∂ρ.prod μK
  else j * Λ g

local notation "B" => diagonalValue (p := p) hK hρ b μK σ ρ

/-- The two triangular kernels at the same rational root. The covering
weight uses the power of the root as its diagonal. -/
def diagonalTerm (a j : ℂ) (t : Fin 2 → Kˣ) : ℂ :=
  n * B a j t (splitAbelKernel K P.linear (R t)) -
    B a j (t ^ n) (splitCoverAbelKernel C P.cover (R t))

omit [BorelSpace (N)] [MeasurableSpace (N)] [NumberField K]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
private theorem lift_regular_sum (z : RegularSplitPair K → ℂ) (S : Finset (RegularSplitPair K))
    (hz : ∀ t ∉ S, z t = 0) :
    HasSum (fun t : Fin 2 → Kˣ => if ht : Function.Injective t then z ⟨t,ht⟩ else 0) (∑ t ∈ S, z t) := by
  refine (hasSum_subtype_iff_of_support_subset (s := {t : Fin 2 → Kˣ | Function.Injective t}) ?_).mp ?_
  · intro t ht
    by_contra hn
    exact ht (dite_eq_right (show ¬ Function.Injective t from hn))
  · have he : HasSum z (∑ t ∈ S, z t) := hasSum_sum_of_ne_finset_zero hz
    apply he.congr_fun
    intro t
    simp only [Function.comp_apply,dite_eq_left t.property]

omit [BorelSpace (N)] [μK.IsHaarMeasure] [σ.IsAddHaarMeasure] [ρ.IsAddHaarMeasure] in
theorem diagonalTerm_hasSum (a j : ℂ) :
    HasSum (P.diagonalTerm hK hρ b μK σ ρ a j)
      (a * P.abelWeightDifference hK hρ b ρ μK + (n : ℂ) * j * P.jordanMass μK σ ρ) := by
  have hΛ : Λ 0 = 0 := by simp [jordanPrimitiveMass, jordanArchPrimitive]
  have hu : kpTraceAntiGenuine ι C.ε P.cover := by
    rw [P.pair.2.2.2]
    exact P.pair.2.1.antiGenuine d.T _
  have h₀ := lift_regular_sum (P.ordinaryAbelWeight hK hρ b ρ μK) R₀ (by
    intro t ht
    simp only [ordinaryAbelWeight, ← splitOrbitTest_abel K t, splitOrbitTest_eq_zero K P.linear ht,
      Pi.zero_apply, mul_zero, integral_zero])
  have h₁ := lift_regular_sum (P.coverAbelWeight hK hρ b ρ μK) R₁ (by
    intro t ht
    unfold coverAbelWeight
    split
    · next hi => simp only [← splitPowerTest_abel C P.cover t hi,
        splitPowerTest_support (C := C) (U := P.cover) t ht, Pi.zero_apply, mul_zero, integral_zero]
    · rfl)
  have h₂ := ordinaryJordanRoot_hasSum (Λ) hΛ P.linear
  have h₃ := coverJordanRoot_hasSum C (Λ) hΛ P.cover hu
  have H := ((((h₀.mul_left a).add (h₂.mul_left j)).mul_left (n : ℂ))).sub
    ((h₁.mul_left a).add (h₃.mul_left j))
  rw [P.abelWeightDifference_eq_sum, jordanMass]
  convert H using 1
  · funext t
    simp only [diagonalTerm,diagonalValue,scalarRootTerm,pow_one]
    by_cases hi : Function.Injective t
    · simp only [dite_eq_left hi,ite_eq_left hi,mul_zero,add_zero,ordinaryAbelWeight,coverAbelWeight]
      by_cases hp : Function.Injective (t ^ n)
      · simp only [dite_eq_left hp,ite_eq_left hp,mul_zero,add_zero]
      · simp only [dite_eq_right hp,ite_eq_right hp,mul_zero,zero_add]
        have he : splitCoverAbelKernel C P.cover (R t) = coverJordanAdeleTest C P.cover (t 0 ^ n) :=
          funext fun x => splitCoverAbelKernel_scalar C P.cover ((pair_constant_iff _).mp hp) x
        rw [he]
    · have hc := (pair_constant_iff _).mp hi
      have hp : ¬ Function.Injective (t ^ n) := fun h => hi fun i j he => h (congrArg (· ^ n) he)
      simp only [dite_eq_right hi,ite_eq_right hi,dite_eq_right hp,ite_eq_right hp,mul_zero,zero_add]
      have he : splitCoverAbelKernel C P.cover (R t) = coverJordanAdeleTest C P.cover (t 0 ^ n) :=
        funext fun x => splitCoverAbelKernel_scalar C P.cover ((pair_constant_iff _).mp hp) x
      rw [he,congrArg (rationalDiagonal K) hc,splitAbelKernel_scalar]
  · ring

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
