import Langlands.Covering.KazhdanPatterson.KPJointPeriodSplit
import Langlands.Covering.KazhdanPatterson.KPJointCoverSelected
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic

/-! # The genuine discrete contribution to a covering period -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (1+1) 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ


variable {C hδ}

namespace CoverPeriodModel
variable {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    (A : C.CoverPeriodModel hδ β)
local notation "U" => A.unitary
local notation "τ" => A.volume
open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open scoped _root_.InnerProductSpace _root_.Topology
local notation "P" => C.jointCoverBase hδ
local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe
private local instance : T2Space X := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology

/-- A product with continuous rows in the common quotient model and a right
factor whose adjoint commutes with the genuine discrete projection. -/
structure Factorization (L : H →L[ℂ] H) where
  S : H →L[ℂ] H
  T : H →L[ℂ] H
  k : X → H
  m : X → H
  left : HasPeriodRows U S k
  right : HasPeriodRows U T m
  comm : Commute (P).starProjection T.adjoint
  product : S * T.adjoint = L

open private quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator

private theorem comm_adjoint [IsFiniteMeasure δ] [β.IsHaarMeasure]
    (f : C_c(M, ℂ)) {T : H →L[ℂ] H} (hT : ∀ v, T v = ∫ g, f g • R g v ∂β) :
    Commute (P).starProjection T.adjoint := by
  have he : T * (P).starProjection = (P).starProjection * T := by
    ext1 x
    have hi : Integrable (fun g => f g • R g x) β :=
      (f.continuous.smul (quotient_continuous C hδ x)).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      hT, hT, ← (P).starProjection.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with g
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    rw [map_smul]
    exact congrArg (fun y : H => f ((QuotientGroup.mk' (kpSplitCentreLift D)) a) • y) (starProjection_map_comm (kpL2RightAction δ hδ)
      (fun b y => (kpL2RightTranslate δ hδ b).norm_map y) (Q := P) (C.jointCoverBase_map hδ) a x).symm
  have hs := congrArg star he
  rw [star_mul, star_mul, (isSelfAdjoint_starProjection P).star_eq] at hs
  exact hs

/-- Compactly supported continuous convolutions yield the row and commutation
conditions of a factorization. -/
theorem factorization_of_convolution [IsFiniteMeasure δ] [β.IsHaarMeasure]
    {L S T : H →L[ℂ] H} (f g : C_c(M, ℂ))
    (hS : ∀ v, S v = ∫ a, f a • R a v ∂β) (hT : ∀ v, T v = ∫ a, g a • R a v ∂β)
    (he : S * T.adjoint = L) : Nonempty (A.Factorization L) := by
  obtain ⟨k,hk⟩ := (A.diagonal f hS).exists_periodRows
  obtain ⟨m,hm⟩ := (A.diagonal g hT).exists_periodRows
  exact ⟨⟨S,T,k,m,hk,hm,comm_adjoint g hT,he⟩⟩

variable {A} {L : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ}

/-- The part of the row integral orthogonal to the genuine discrete spectrum. -/
def Factorization.remainder (F : A.Factorization L) (B : Set Y) : ℂ :=
  ∫ x in C.periodProjection ⁻¹' B, inner ℂ (((P)ᗮ).orthogonalProjectionOnto (F.k x))
    (((P)ᗮ).orthogonalProjectionOnto (F.m x)) ∂τ

variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- Subtracting the complementary row pairing leaves precisely the cutoff
of the genuine discrete operator, in the common quotient realization. -/
theorem Factorization.split (F : A.Factorization L) (hβ : C.ProjectionMeasure (δ₀) β)
    (f : C_c(M, ℂ)) (hL : ∀ v, L v = ∫ g, f g • R g v ∂β)
    (hc : IsTraceClass (C.jointCoverDiscrete hδ L)) {B : Set Y} (hm : MeasurableSet B)
    (hb : IsCompact B) :
    C.coveringPeriod f B - F.remainder B = operatorTrace
      (Automorphic.GroupSchemeFunctions.quotientL2Indicator
        (C.periodProjection_proper.isCompact_preimage hb).measurableSet ∘L
          isometryConj (U).symm (C.jointCoverDiscrete hδ L)) := by
  have : β.IsHaarMeasure := hβ.1
  have := A.compatible.regular
  have := leftQuotient_locallyCompactSpace Γ
  have : SecondCountableTopology X := TopologicalSpace.Quotient.secondCountableTopology
    (leftQuotient_isOpenQuotientMap Γ).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology H := (U).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have hd := F.left.diagonal F.right
  rw [F.product] at hd
  have hi := A.integral hβ f hL 1 (by rw [one_smul]; exact hd :
    HasContinuousDiagonal ((1 : ℂ) • isometryConj (U).symm L) (fun x => inner ℂ (F.k x) (F.m x))) hm
  rw [one_mul] at hi
  have hc' : IsTraceClass (F.S * F.T.adjoint * (P).starProjection) := by rw [F.product]; exact hc
  have hs := F.left.split F.right (P) F.comm hc' (C.periodProjection_proper.isCompact_preimage hb)
  rw [F.product] at hs
  rw [sub_eq_iff_eq_add, hi]
  exact hs

theorem Factorization.tendsto (F : A.Factorization L) (hβ : C.ProjectionMeasure (δ₀) β)
    (f : C_c(M, ℂ)) (hL : ∀ v, L v = ∫ g, f g • R g v ∂β)
    (hc : IsTraceClass (C.jointCoverDiscrete hδ L)) {B : ℝ → Set Y}
    (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => C.coveringPeriod f (B i) - F.remainder (B i)) atTop
      (𝓝 (operatorTrace (C.jointCoverDiscrete hδ L))) := by
  have hτ : Tendsto (fun i => τ (C.periodProjection ⁻¹' (B i))ᶜ) atTop (𝓝 0) := by
    refine ho.congr' (Eventually.of_forall fun i => ?_)
    exact ((C.periodProjection_preserving hβ A.compatible).measure_preimage (hm i).compl.nullMeasurableSet).symm
  refine (periodTrace_tendsto U (fun i => (C.periodProjection_proper.isCompact_preimage (hb i)).measurableSet)
    hτ hc).congr' ?_
  exact Eventually.of_forall fun i => (F.split hβ f hL hc (hm i) (hb i)).symm

variable (V : Finset (FinitePlace K))
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)

/-- The same spectral correction and slopes as for the scaled complementary
row integrals suffice for the scaled covering periods. -/
theorem spectralAsymptotic (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {J : Words → H →L[ℂ] H} (F : ∀ l, A.Factorization (J l))
    (f : Words → C_c(M, ℂ)) (hJ : ∀ l v, J l v = ∫ g, f l g • R g v ∂β)
    (hc : ∀ l, IsTraceClass (C.jointCoverDiscrete hδ (J l))) (z : Words → ℂ)
    (he : SpectralAsymptotic V 0 (fun i l => z l * (F l).remainder (B i))) :
    SpectralAsymptotic V (fun l => z l * operatorTrace (C.jointCoverDiscrete hδ (J l)))
      (fun i l => z l * C.coveringPeriod (f l) (B i)) := by
  obtain ⟨t,ht,he⟩ := he
  refine ⟨t,ht,fun l => ?_⟩
  obtain ⟨a,ha⟩ := he l
  simp only [Pi.zero_apply, zero_add] at ha
  have hd := (F l).tendsto hβ (f l) (hJ l) (hc l) hm hb ho
  refine ⟨a, ((hd.const_mul (z l)).add ha).congr' (Eventually.of_forall fun i => ?_)⟩
  ring

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
