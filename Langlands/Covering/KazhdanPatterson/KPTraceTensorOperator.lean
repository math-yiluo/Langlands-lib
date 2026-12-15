import Langlands.Covering.KazhdanPatterson.KPTraceArchConvolution
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity

/-! # Trace-class operators associated with covering tensors -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u
open scoped NNReal
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity CoverStandardRadicalLifts
open scoped Classical

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
local notation "GL" => Langlands.GeneralLinear n F

/-- The modular character argument works uniformly at all completions. -/
theorem kpTrace_linear_rightHaar [LocallyCompactSpace GL] [T2Space GL]
    [MeasurableSpace GL] [BorelSpace GL] (μ : Measure GL) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant := by
  have hs (a : Fˣ) : Measure.modularCharacter (Matrix.GeneralLinearGroup.scalar (Fin n) a) = 1 := by
    change Measure.modularCharacterFun _ = 1
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
    have he : (fun x : GL => x * Matrix.GeneralLinearGroup.scalar (Fin n) a) =
        (fun x : GL => Matrix.GeneralLinearGroup.scalar (Fin n) a * x) := by
      funext x
      exact (Matrix.GeneralLinearGroup.scalar_commute a x).symm
    have hm : Measure.map (fun x : GL => x * Matrix.GeneralLinearGroup.scalar (Fin n) a) μ = μ := by
      rw [he, map_mul_left_eq_self]
    have hf (ν : Measure GL) [ν.IsHaarMeasure] (hν : ν = μ) :
        Measure.haarScalarFactor ν μ = 1 := by
      subst ν
      exact Measure.haarScalarFactor_self _
    exact hf _ hm
  have ht (g : GL) : Measure.modularCharacterFun g = 1 :=
    RankinSelberg.GeneralLinearUnimodularity.character_eq_one Measure.modularCharacter hs g
  constructor
  intro g
  have : (Measure.map (fun x : GL => x * g) μ).Regular :=
    Measure.Regular.map (μ := μ) (Homeomorph.mulRight g)
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.map (fun x : GL => x * g) μ) μ,
    ← Measure.modularCharacterFun_eq_haarScalarFactor, ht, one_smul]
end Local

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D σ

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpSplitCentreQuotientAction D ν hν

variable {v : Global.FinitePlace K} {B : Type u} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)
  [IsTopologicalGroup τ.Extension] [BorelSpace τ.Extension]

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "Y" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
variable [∀ i, MeasurableSpace (D.localCocycle i).Extension]
  [∀ i, BorelSpace (D.localCocycle i).Extension]

omit [NeZero n] in
include hπ in
theorem kpTrace_local_cover_Haar (i : V) (μ : Measure (Y i)) [μ.IsHaarMeasure] :
    SigmaFinite μ ∧ μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  obtain ⟨ht,hl,hs⟩ := kpTrace_place_topology K r i
  obtain ⟨ht',hl',hs'⟩ := kpTrace_local_cover_topology (D.localCocycle i) (hπ i)
  let : MeasurableSpace ((L) i) := borel _
  let : BorelSpace ((L) i) := ⟨rfl⟩
  let := kpTrace_linear_rightHaar (Measure.haar : Measure ((L) i))
  have hk : IsCompact ((projection (D.localCocycle i)).ker : Set (Y i)) := by
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact (Set.finite_range _).isCompact
  let := isMulRightInvariant_of_openMap_compact_ker (projection (D.localCocycle i))
    (hπ i).continuous (hπ i).isOpenMap hk μ Measure.haar
  exact ⟨inferInstance,inferInstance,Langlands.isInvInvariant_of_isMulRightInvariant μ⟩

local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)

/-- A trace-class integral operator on the automorphic space, with specified
central character, genuineness, discrete image and left symmetries. -/
def kpTraceTensorOperator (η : Subgroup.center E →* ℂˣ) (ε : A →* ℂˣ)
    [MeasurableSpace M] (μ : Measure M) (U F : M → ℂ) (T : H →L[ℂ] H) : Prop :=
  (∀ x, T x = ∫ g, F g • R g x ∂μ) ∧ IsTraceClass T ∧
  (∀ x, T x ∈ discretePart (kpL2RightAction ν hν)) ∧
  (∀ x, T x ∈ kpCentralEigenspace hν η) ∧ (∀ x, T x ∈ kpGenuineL2 ν hν ε) ∧
  (∀ k : E, (∀ g, U (q k * g) = U g) → ∀ x, kpL2RightAction ν hν k (T x) = T x)

include hOpen hπ hσ hν in
theorem kpTraceTensorFactors.exists_operator (m : ∀ i : V, Measure (Y i)) [∀ i, (m i).IsHaarMeasure]
    {ε : A →* ℂˣ} {f : ∀ i : V, (L) i → ℂ} {t : ∀ i : V, Y i → ℂ}
    (ht : kpTraceTensorFactors D ε f t)
    (hl : ∀ v : Global.FinitePlace K, IsLocallyConstant (t (.inl v)))
    (ha : kpTraceArchConvolution D m ε t)
    {b : τ.Extension → ℂ} (hb : t (.inl v) = b ∘ e) (hc : IsCoverSupercuspForm τ b)
    (he : IsHomeomorph e) (heq : ∀ a, projection τ (e a) = a.right)
    (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) (hne : ν ≠ 0) [IsFiniteMeasure ν]
    (η : Subgroup.center E →* ℂˣ) (hε : ∀ a, η ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant] (c : ℂ) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (s : KPTraceCentralTest Γ),
      (∀ (z : Subgroup.center E) (y : Subgroup.center M), q z.val = y.val → s.ω y = η z) →
      s.f = kpTraceAdelicCoverTest D hOpen hπ hr hA α c t →
      ∃ T, kpTraceTensorOperator D σ hν η ε μ s.f s.cut T ∧
        kpTraceOperatorTrace Γ μ s.cut (operatorTrace T) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro _ _ _ _ _ _ μ _ _ s hz hs
  obtain ⟨T,hT,hz',hg,hk⟩ := exists_kpTraceCoverOperator hOpen hν hne η ε hε μ s hz
  have hm (i : V) := kpTrace_local_cover_Haar D hπ i (m i)
  let : ∀ i, SigmaFinite (m i) := fun i => (hm i).1
  let : ∀ i, (m i).IsInvInvariant := fun i => (hm i).2.2
  have h := ht.supercuspTensor D hOpen hπ e m hl ha hb hc
  obtain ⟨htr,hd,ht'⟩ := h.traceClass D hOpen hπ σ hσ hν e m he heq hr hA hne α c μ s T hT hs
  exact ⟨T,⟨hT.1,htr,hd,hz',hg,hk⟩,ht'⟩

end Langlands.KazhdanPatterson
