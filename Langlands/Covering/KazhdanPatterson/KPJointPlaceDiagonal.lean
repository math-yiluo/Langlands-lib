import Langlands.Covering.KazhdanPatterson.KPJointSplitPlaceAbel
import Langlands.Covering.KazhdanPatterson.KPJointSignedDiagonal
import Langlands.Covering.KazhdanPatterson.KPJointSplitPowerProper

/-! # A finite sum by place and ordered diagonal for a signed pair -/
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
variable (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) L)
local notation "X" => Adeles K × (↥(jordanCompact K))
local notation "T" => Fin 2 → Kˣ
local notation "Z" => ordinaryDiagonal K
local notation "A" => placeAbelIntegral K hK hρ b (ρ.prod μK)
local notation "B" => diagonalValue (p := p) hK hρ b μK σ ρ
local notation "v₀" => (Sum.inl p.place : Global.Place K)

/-- Assign the scalar primitive to its defining archimedean place. At regular
pairs take the local weight with the rational coroot correction. -/
def placeDiagonalValue (a j : ℂ) (t : T) (g : X → ℂ) (v : Global.Place K) : ℂ :=
  if ht : Function.Injective t then a * A ⟨t,ht⟩ g v
  else if v = v₀ then j * Λ g else 0

local notation "E" => placeDiagonalValue (p := p) hK hρ b μK σ ρ

/-- The two weights use the diagonal of the root and of the power respectively. -/
def placeDiagonalTerm (a j : ℂ) (t : T) (v : Global.Place K) : ℂ :=
  n * E a j t (splitAbelKernel K P.linear (R t)) v -
    E a j (t ^ n) (splitCoverAbelKernel C P.cover (R t)) v

local notation "J" => P.placeDiagonalTerm hK hρ b μK σ ρ

include hmax
omit [σ.IsAddHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
theorem placeDiagonalValue_finite_hasSum (a j : ℂ) (t : T) {g : X → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    (Function.support (E a j t g)).Finite ∧ HasSum (E a j t g) (B a j t g) := by
  unfold placeDiagonalValue diagonalValue
  by_cases ht : Function.Injective t
  · simp only [dite_eq_left ht]
    obtain ⟨hf,hs⟩ := finite_placeAbelIntegral K hK hρ hmax b (ρ.prod μK) ⟨t,ht⟩ hg hc
    exact ⟨hf.subset (fun v hv hz => hv (mul_eq_zero_of_right _ hz)), hs.mul_left a⟩
  · simp only [dite_eq_right ht]
    refine ⟨(Set.finite_singleton v₀).subset (fun v hv => ?_), ?_⟩
    · exact Classical.byContradiction fun hn => hv (ite_eq_right hn)
    · simpa only [ite_true] using (hasSum_single (f := fun v => if v = v₀ then j * Λ g else 0)
        v₀ (fun _ hn => ite_eq_right hn))

omit hmax [BorelSpace (N)] [MeasurableSpace (N)] [NumberField K]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
private theorem finite_hasSum_sub {I : Type} (c : ℂ) {g₀ g₁ : I → ℂ} {z₀ z₁ : ℂ}
    (h₀ : (Function.support g₀).Finite ∧ HasSum g₀ z₀)
    (h₁ : (Function.support g₁).Finite ∧ HasSum g₁ z₁) :
    (Function.support (fun i => c * g₀ i - g₁ i)).Finite ∧
      HasSum (fun i => c * g₀ i - g₁ i) (c * z₀ - z₁) := by
  refine ⟨(h₀.1.union h₁.1).subset ?_, (h₀.2.mul_left c).sub h₁.2⟩
  intro v hv
  by_contra hn
  change ¬ (g₀ v ≠ 0 ∨ g₁ v ≠ 0) at hn
  simp only [not_or,not_not] at hn
  exact hv (show c * g₀ v - g₁ v = 0 by rw [hn.1,hn.2,mul_zero,sub_zero])

omit hmax [BorelSpace (N)] [MeasurableSpace (N)]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
private theorem compact_slice {g : (↥Z) → X → ℂ} (hc : Continuous (Function.uncurry g))
    (hf : ∃ V₀ : Set (↥Z), IsCompact V₀ ∧ ∃ U : Set X, IsCompact U ∧
      ∀ z x, g z x ≠ 0 → z ∈ V₀ ∧ x ∈ U) (z : Z) :
    Continuous (g z) ∧ HasCompactSupport (g z) := by
  obtain ⟨_,_,_,hU,h⟩ := hf
  exact ⟨hc.comp (show Continuous fun x : X => (z,x) from continuous_const.prodMk continuous_id),
    HasCompactSupport.of_support_subset_isCompact hU fun x hx => (h z x hx).2⟩

omit [σ.IsAddHaarMeasure] in
theorem placeDiagonalTerm_finite_hasSum (a j : ℂ) (t : T) :
    (Function.support (J a j t)).Finite ∧
    HasSum (J a j t) (P.diagonalTerm hK hρ b μK σ ρ a j t) := by
  obtain ⟨hc₀,hf₀⟩ := compact_slice (g := splitAbelKernel K P.linear)
    (continuous_splitAbelKernel K P.linear) (compact_splitAbelKernel K P.linear) (R t)
  obtain ⟨hc₁,hf₁⟩ := compact_slice (g := splitCoverAbelKernel C P.cover)
    (continuous_splitCoverAbelKernel C P.cover) (compact_splitCoverAbelKernel C P.cover) (R t)
  unfold placeDiagonalTerm diagonalTerm
  exact finite_hasSum_sub (n : ℂ)
    (placeDiagonalValue_finite_hasSum (p := p) hK hρ b μK σ ρ hmax a j t hc₀ hf₀)
    (placeDiagonalValue_finite_hasSum (p := p) hK hρ b μK σ ρ hmax a j (t ^ n) hc₁ hf₁)

local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "Γ" => Subgroup.subgroupOf Δ Z
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
private local instance : DiscreteTopology (Γ) := discreteTopology_subgroupOf Δ Z
private local instance : T2Space (Z) := Topology.IsEmbedding.subtypeVal.t2Space

omit hmax [BorelSpace (N)] [MeasurableSpace (N)]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
private theorem rationalDiagonal_preimage_finite {V₀ : Set (↥Z)} (h : IsCompact V₀) :
    (R ⁻¹' V₀).Finite := by
  have hc : IsClosed (Γ : Set (↥Z)) := Subgroup.isClosed_of_discreteTopology
  have hk : IsCompact (Subtype.val ⁻¹' V₀ : Set (↥Γ)) := hc.isClosedEmbedding_subtypeVal.isCompact_preimage h
  have hf := Set.Finite.preimage (rationalDiagonalEquiv K).injective.injOn hk.finite_of_discrete
  exact hf

omit [σ.IsAddHaarMeasure] in
theorem placeDiagonalTerm_finite (a j : ℂ) :
    (Function.support (Function.uncurry (J a j))).Finite := by
  obtain ⟨V₀,hV₀,_,_,h₀⟩ := compact_splitAbelKernel K P.linear
  obtain ⟨V₁,hV₁,_,_,h₁⟩ := compact_splitCoverAbelKernel C P.cover
  have hf := rationalDiagonal_preimage_finite (hV₀.union hV₁)
  refine (hf.biUnion (fun t _ =>
    (P.placeDiagonalTerm_finite_hasSum hK hρ b μK σ ρ hmax a j t).1.image (Prod.mk t))).subset ?_
  rintro ⟨t,v⟩ hv
  have ht : R t ∈ V₀ ∪ V₁ := by
    by_contra hn
    have he₀ : splitAbelKernel K P.linear (R t) = 0 :=
      funext fun x => Classical.byContradiction fun hx => hn (Or.inl (h₀ (R t) x hx).1)
    have he₁ : splitCoverAbelKernel C P.cover (R t) = 0 :=
      funext fun x => Classical.byContradiction fun hx => hn (Or.inr (h₁ (R t) x hx).1)
    apply hv
    simp [placeDiagonalTerm, placeDiagonalValue, he₀, he₁, placeAbelIntegral,
      jordanPrimitiveMass, jordanArchPrimitive]
  exact Set.mem_biUnion (x := t) ht ⟨v,hv,rfl⟩

omit [σ.IsAddHaarMeasure] in
theorem tsum_placeDiagonalTerm (a j : ℂ) :
    (∑' v, ∑' t, J a j t v) = a * P.abelWeightDifference hK hρ b ρ μK + n * j * P.jordanMass μK σ ρ := by
  have hf := P.placeDiagonalTerm_finite hK hρ b μK σ ρ hmax a j
  have hs : Summable (Function.uncurry (J a j)) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun x hx =>
      Classical.byContradiction fun hn => hx (hf.mem_toFinset.mpr hn)
  rw [hs.tsum_comm]
  simp_rw [fun t => (P.placeDiagonalTerm_finite_hasSum hK hρ b μK σ ρ hmax a j t).2.tsum_eq]
  exact (P.diagonalTerm_hasSum hK hρ b μK σ ρ a j).tsum_eq

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
