import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedTensor
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicMatching
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalUnit

/-! # Restricted families from normalized local central averages -/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)
open scoped Classical Pointwise RestrictedProduct
attribute [local instance] trivialCoefficientAction

/-- Central averaging gives a full test for continuous compactly supported
functions, including over the infinite places. -/
theorem isKPFullTest_average_of_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure] {ω : Subgroup.center G →* ℂˣ}
    (hω : Continuous ω) {f : G → ℂ} (hf : Continuous f) (hk : HasCompactSupport f) :
    IsKPFullTest ω (centerAverage μ ω f) := by
  have hr : μ.IsMulRightInvariant := by
    constructor
    intro z
    have he : (fun y : Subgroup.center G => y * z) = fun y => z * y :=
      funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp z.property y.val)
    rw [he, map_mul_left_eq_self]
  refine ⟨?_,centerAverage_mul μ ω f,tsupport f,hk,?_⟩
  · have hZ : IsClosed (Subgroup.center G : Set G) := by
      rw [Subgroup.coe_center, ← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    apply continuous_iff_continuousAt.mpr
    intro g
    obtain ⟨N,hN,hg⟩ := exists_compact_mem_nhds g
    let A : Set (Subgroup.center G) := Subtype.val ⁻¹' (tsupport f * N⁻¹)
    have hA : IsCompact A := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.isCompact.mul hN.inv)
    let F := fun (x : G) (z : Subgroup.center G) => f (z.val * x) * (ω z : ℂ)
    have hc : Continuous (fun y : G × Subgroup.center G => F y.1 y.2) :=
      (hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
        (Units.continuous_val.comp (hω.comp continuous_snd))
    have hz (x : G) (z : Subgroup.center G) (hx : x ∈ N) (hz : z ∉ A) : F x z = 0 := by
      have h : z.val * x ∉ tsupport f := fun h => hz ⟨_,h,x⁻¹,by simpa,by simp [mul_assoc]⟩
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _
    exact (continuousOn_integral_of_compact_support (μ := μ) (f := F) hA hc.continuousOn hz).continuousAt hg
  · intro g hg
    by_contra! hn
    apply hg
    unfold centerAverage
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have h : z.val * g ∉ tsupport f := fun h => hn z⁻¹ _ h (by simp)
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _

private theorem restricted_of_units {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] {K : ∀ i, Subgroup (G i)}
    {ω : ∀ i, Subgroup.center (G i) →* ℂˣ} {f : ∀ i, G i → ℂ}
    (h : ∀ i, IsKPFullTest (ω i) (f i))
    (hk : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ kpTraceCentralLevelUnit (K i) (f i)) :
    IsKPRestrictedTest K ω f := by
  refine ⟨h,?_⟩
  filter_upwards [hk] with i hi
  refine ⟨hi.1,hi.2.1,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := hi.2.2 x hx
  exact ⟨z⁻¹,_,hz,by simp⟩

private theorem continuous_insert {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (K : ∀ i, Subgroup (G i)) [DecidableEq ι] (i : ι) :
    Continuous (RestrictedProduct.mulSingle K i) := by
  let S : Set ι := {i}ᶜ
  let f : G i → Πʳ j, [G j, K j]_[Filter.principal S] :=
    fun g => ⟨Pi.mulSingle i g, fun j hj => by
      have hji : j ≠ i := hj
      simp [Pi.mulSingle_eq_of_ne hji]⟩
  have hf : Continuous f :=
    RestrictedProduct.continuous_rng_of_principal.mpr (_root_.continuous_mulSingle i)
  have hS : Filter.cofinite ≤ Filter.principal S := by simp [S]
  exact (RestrictedProduct.continuous_inclusion hS).comp hf

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "Jₙ" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

private theorem continuous_linear (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (w : V) :
    Continuous ((χ') χ w) := by
  have hφ : Continuous ((ω) χ) := kpTraceLinearCharacter_continuous (Nat.succ_pos r)
    (centralIdeleCharacter K χ).continuous
  have hq : Continuous (kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)) :=
    (kpOrbitNormalize (K := K) (Nat.succ_ne_zero r)).continuous.comp
      (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)).continuous
  exact hφ.comp ((hq.comp ((continuous_insert J w).comp continuous_subtype_val)).subtype_mk _)

private theorem continuous_cover {Ω : Z →* ℂˣ} (hΩ : Continuous Ω) (w : V) :
    Continuous (kpTraceCoverRestriction D Ω w) := by
  exact hΩ.comp ((((D).continuous_localEmbedding C.levels w).comp continuous_subtype_val).subtype_mk _)

private theorem tail_equal {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : kpTraceTensorFactors D C.ε.val f u) :
    ∀ᶠ w : V in cofinite, f w = kpTraceLinearTailUnit w ∧ u w = kpTraceTailUnit D C.ε.val w := by
  filter_upwards [h.2.2.1,h.2.2.2.1.eventually_eq_one,h.2.2.2.2.2.2,
    eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hf hu hs he
  refine ⟨funext fun x => by rw [hf,he]; rfl,?_⟩
  funext x
  by_cases hx : x.right ∈ Jₙ w
  · have hk : sectionMap ((D).localCocycle w) x.right ∈ (D).liftedLevel w :=
      ((D).mem_liftedLevel_iff _ _).mpr ⟨rfl,hx⟩
    conv_lhs => rw [← inl_mul_sectionMap _ x, h.2.2.2.1.genuine, hu _ hk, mul_one]
    rw [he] at hx
    exact (ite_eq_left hx).symm
  · have hz : u w x = 0 := by_contra fun h' => hx (hs x h')
    rw [he] at hx
    exact hz.trans (ite_eq_right hx).symm

/-- Every pair of admissible compact tensor factors gives restricted
families after averaging with these local measures and characters. -/
def HasRestrictedAverages [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) : Prop :=
  ∀ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), kpTraceTensorFactors D C.ε.val f u →
    C.HasRestrictedPair χ Ω (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u)

/-- The factorization for all compact tensors forces the required unit
normalizations, hence gives restricted averages for every such tensor. -/
theorem RealizesRestrictedTensor.restrictedAverages
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ) : C.HasRestrictedAverages m p χ Ω := by
  unfold RealizesRestrictedTensor at h
  have hn := (h.averages C).normalized C
  obtain ⟨hl,_,hlc,hb,_,hbc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  intro f u ht
  have hfu := C.tail_equal ht
  constructor
  · apply restricted_of_units
    · intro w
      exact isKPFullTest_average_of_continuous (m w) (continuous_linear χ w) (ht.1 w) (ht.2.1 w)
    · filter_upwards [hn,hfu,kpTrace_compact_open_levels (K := K) 1 (r+1),
        eventually_adelicTameLinearLevel_eq (K := K) 1 (r+1)] with w hw he hk hJ
      refine ⟨hk.1,?_⟩
      rw [kpTensorCentralAverages, he.1, hJ]
      exact kpTraceLinearTailUnit_level (Nat.succ_ne_zero r) w _ _ hw.1
  · apply restricted_of_units
    · intro w
      exact isKPFullTest_average_of_continuous (p w) (C.continuous_cover h.1.2.1 w)
        (ht.2.2.2.2.1 w) (ht.2.2.2.2.2.1 w)
    · have hfin : ∀ᶠ w : V in cofinite, w ∉ Set.range Sum.inr :=
        (Set.finite_range _).compl_mem_cofinite
      filter_upwards [hn,hfu,hfin,eventually_kpNumberFieldTamePlaces (K := K) n] with w hw he hf hv
      refine ⟨?_,?_⟩
      · cases w with
        | inr v => exact (hf ⟨v,rfl⟩).elim
        | inl v => exact (C.tameLevel_compact_open v hv).1
      · rw [kpTensorCentralAverages, he.2]
        exact kpTraceTailUnit_level D (Nat.succ_ne_zero r) C.ε.val w hv _ _ hw.2

open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "σ" => C.rationalLift
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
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
local notation "H₀" => Lp ℂ 2 (canonicalMeasure K GLG)
variable [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))] [IsFiniteMeasure δ]
  {μG : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant]

private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

/-- A regular compact tensor yields product cuts using the prescribed
characters with no further local support or unit hypotheses on its averages. -/
theorem RealizesRestrictedTensor.exists_productCuts
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    {b t : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ)
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : kpTraceLinearRegularity f) (hg : C.CoverRegularity μᵥ u)
    (hfac : kpTraceTensorFactors D C.ε.val f u)
    [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
    [ν.IsHaarMeasure] [ρ.IsHaarMeasure] (hn : δ ≠ 0) :
    ∃ (s : KPTraceCentralTest Δ) (t' : KPTraceCentralTest Γ) (A : H₀ →L[ℂ] H₀)
      (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ),
      s.μ = ν ∧ t'.μ = ρ ∧ C.HasProductCuts hδ χ Ω μG
      (kpTensorCentralAverages m ((χ') χ) f) (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u)
      s t' A T := by
  exact RealizesTensor.exists_productCuts C hδ h μᵥ hf hg hfac (h.restrictedAverages C f u hfac) hn

end KPTraceCoverData
end Langlands.KazhdanPatterson
