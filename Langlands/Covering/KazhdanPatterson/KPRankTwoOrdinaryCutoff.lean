import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelTranslation
import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalPeriod
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable {F : Type} [Field F] [NumberField F]
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
open Langlands.TraceFormula Langlands.Analysis.OperatorIdeals
  Langlands.Global.AdelicBlockEisensteinGeometry
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (1+1))
local notation "K₀" => standardCompactPoints F 2
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "τ" => LeftCosetSpace.rightTranslate Γ
local notation "Disc" => discreteSpectrum F G hGL
open Langlands.Automorphic.DiscreteHeckeIsolation
local notation "L₂" => CanonicalL2 F 1
local notation "dg" => (Measure.haar : Measure H)
local notation "R₀" => canonicalIntegratedAction F G hGL

/-- The ordinary integrated action with the integral bound supplied by compact support. -/
def ordinaryAction (u : C_c(H, ℂ)) : L₂ →L[ℂ] L₂ :=
  R₀ u (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)

theorem ordinaryAction_smul (z : ℂ) (u : C_c(H, ℂ)) : ordinaryAction (z • u) = z • ordinaryAction u := by
  have hu : Integrable u dg := u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  have hz : Integrable (z • u : C_c(H, ℂ)) dg :=
    (z • u).continuous.integrable_of_hasCompactSupport (z • u).hasCompactSupport
  ext1 x
  change canonicalL2IntegratedAction hGL (z • u : C_c(H, ℂ)) hz x = z • canonicalL2IntegratedAction hGL u hu x
  rw [canonicalL2IntegratedAction_apply, canonicalL2IntegratedAction_apply, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => mul_smul z (u g) _

private theorem adelic_smul (z : ℂ) {u : C_c(H, ℂ)} (hu : IsAdelicTestFunction F G u) :
    IsAdelicTestFunction F G (z • u : C_c(H, ℂ)) := by
  obtain ⟨⟨hc,hs,L,hLo,hL⟩,_,M,hMo,hM⟩ := hu
  refine ⟨⟨(z • u).continuous, fun b => ?_, L,hLo,fun l hl g => ?_⟩, (z • u).hasCompactSupport,
    M,hMo,fun m hm g => ?_⟩
  · exact (InfinitePlotSmoothFunctions F G).smul_mem z (hs b)
  · exact congrArg (z * ·) (hL l hl g)
  · exact congrArg (z * ·) (hM m hm g)

/-- A product realization yields the spectral splitting, while a single test
realization of the same operator yields its geometric diagonal. -/
theorem ordinaryCutoff_period {T : L₂ →L[ℂ] L₂} {u v w : C_c(H, ℂ)} {a : ℂ}
    (hprod : T = ordinaryAction u * (ordinaryAction v).adjoint)
    (hw : T = a • ordinaryAction w) (ht : IsTraceClass (ordinaryDiscrete (K := F) T))
    {C : Set Y} (hm : MeasurableSet C) (hc : IsCompact C) :
    ordinaryCutoffTrace (K := F) T hm + continuousDiagonal Disc (canonicalRow hGL u) (canonicalRow hGL v) C =
      a * ∫ x in C, canonicalPeriod hGL w x ∂μ := by
  let := separable_canonicalL2 hGL
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hGL
  have hint (f : C_c(H, ℂ)) : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hp : HasContinuousDiagonal T (fun x => inner ℂ (canonicalRow hGL u x) (canonicalRow hGL v x)) := by
    rw [hprod]
    exact canonicalProduct_diagonal hGL u v (hint u) (hint v)
  have hs : HasContinuousDiagonal T (fun x => a * canonicalPeriod hGL w x) := by
    rw [hw]
    exact (canonicalPeriod_diagonal hGL w (hint w)).smul a
  rw [← integral_const_mul, ← hp.unique hs, hprod]
  rw [hprod] at ht
  have he := congrArg star (commute_discrete_canonical hGL v (hint v)).eq.symm
  rw [star_mul, star_mul, (isSelfAdjoint_starProjection Disc).star_eq] at he
  exact (ordinaryCutoffTrace_split (K := F) (canonicalRow_cutoff hGL u (hint u) hc)
    (canonicalRow_cutoff hGL v (hint v) hc) hm (commute_discrete_canonical hGL u (hint u)) he ht).symm

variable (F)
/-- The ordinary geometric cutoff identity for a factored operator. The height
cutoff is translated once, independently of the level and both tests. -/
def OrdinaryCutoffExpansion : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)) (b : InfiniteAdelicGroupPoints F G),
    IsMaximalCompactSubgroup F G K ∧
    let C := fun R => τ (ofInfinite F G b) ⁻¹' canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀) R
    ∃ hm : ∀ R, MeasurableSet (C R), (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => μ (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    let Words := List (W × ℕ × ℤ)
    ∃ (I : Type) (z : I → W → Pair),
      (∀ j w, Hermitian (z j w) ∧ ‖trace (z j w)‖ ≤ 2) ∧ (∀ j, IsHeckePair V (z j)) ∧
      ∀ (u v : C_c(H, ℂ)), IsAdelicTestFunction F G u → LeftFixedAtInfinity K₀ u → LeftFixedOutside V u →
      IsAdelicTestFunction F G v → LeftFixedAtInfinity K₀ v →
      ∀ (B : L₂ →L[ℂ] L₂) (a : ℂ), B = a • (ordinaryAction u * (ordinaryAction v).adjoint) →
      ∃ (c : I → ℂ) (J₀ : ℝ → Words → ℂ), Summable c ∧ LineAsymptotic atTop id J₀ ∧
        ∀ (l : Words),
        let T := ordinaryWordOperator V l * B
        IsTraceClass (ordinaryDiscrete (K := F) T) →
        ∀ (w : C_c(H, ℂ)) (a' : ℂ), T = a' • ordinaryAction w → ∀ R,
          ordinaryCutoffTrace (K := F) T (hm R) + J₀ R l + (∑' i, word l (z i) * c i) =
            a' * ∫ x in C R, canonicalPeriod hGL w x ∂μ

theorem ordinaryCutoffExpansion : OrdinaryCutoffExpansion F := by
  obtain ⟨K,hK₀,hρ,hk,hm,hc,ht,h⟩ := borelContinuous F
  obtain ⟨b,hb⟩ := exists_borelTranslation hk
  let g := ofInfinite F G b
  let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
  let C' := fun R => τ g ⁻¹' C R
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have hp := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hGL g
  have hm' (R) : MeasurableSet (C' R) := hp.measurable (hm R)
  have hc' (R) : IsCompact (C' R) := (LeftCosetSpace.rightTranslateHomeomorph Γ g).isCompact_preimage.mpr (hc R)
  have hm0 (R) : μ (C' R)ᶜ = μ (C R)ᶜ := hp.measure_preimage (hm R).compl.nullMeasurableSet
  refine ⟨K,hK₀,hρ,b,hk,hm',hc',?_,fun V => ?_⟩
  · exact ht.congr (fun R => (hm0 R).symm)
  obtain ⟨I,z,hz,hχ,hw⟩ := h V
  refine ⟨I,z,hz,hχ,fun u v hu hui huo hv hvi B a hB => ?_⟩
  let f := a • u
  have hfi : LeftFixedAtInfinity K₀ f := fun k hk x => congrArg (a * ·) (hui k hk x)
  have hfo : LeftFixedOutside V f := fun w k x => congrArg (a * ·) (huo w k x)
  obtain ⟨U,_,hU,hv'⟩ := hw (leftArgument g f) (leftArgument_adelic g (adelic_smul a hu))
    (hb f hfi) (hfo.leftArgument V b)
  obtain ⟨c,hc₀,hline⟩ := hv' (leftArgument g v) (leftArgument_adelic g hv) (hb v hvi)
  refine ⟨c,_,hc₀,hline,fun l ht w a' he R => ?_⟩
  have hint (q : C_c(H, ℂ)) : Integrable q dg := q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport
  let u' := leftArgument g⁻¹ (U l)
  have hr : RealizesSectionWord V l f u' := by
    have hr' := (hU l).leftArgument V b⁻¹
    rw [map_inv, leftArgument_inv] at hr'
    exact hr'
  have ho : ordinaryAction u' = ordinaryWordOperator V l * ordinaryAction f := hr.operator V (hint f) (hint u')
  have hprod : ordinaryWordOperator V l * B = ordinaryAction u' * (ordinaryAction v).adjoint := by
    simp only [ho, hB, f, ordinaryAction_smul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hd := continuousDiagonal_leftArgument g (U l) (leftArgument g v) (C R)
  rw [leftArgument_inv] at hd
  have hper := ordinaryCutoff_period hprod he ht (hm' R) (hc' R)
  rw [hd] at hper
  rw [add_assoc, sub_add_cancel]
  exact hper

end Langlands.KazhdanPatterson.RankTwoMoments
