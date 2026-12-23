import Langlands.Covering.KazhdanPatterson.KPLeviSphericalModel
import Langlands.Covering.KazhdanPatterson.KPLeviLocalScalars
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut

/-! # Spherical restriction of a discrete Levi summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter _root_.Topology
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Covering.GenuineAutomorphic _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
open private RestrictedFactor.fixed_of_small from Langlands.Covering.KazhdanPatterson.KPRestrictedFactorProof
open private eventually_liftedLevel_mem from Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (B : BlockShape (r+1))
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "M" => coveredLevi P B
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "U" => (D).lift.range.comap (leviPreimage B σ).subtype
local notation "J" => C.twistedLeviEmbedding v B

theorem twistedLeviEmbedding_factor : IsCentralizerFactor J := by
  intro x
  obtain ⟨z,hz,y,he,hy⟩ := C.datum.exists_eq_localCommutant_mul_localEmbedding (.inl v) x.val
  obtain ⟨t,rfl⟩ := (C.traceLocalEquiv v).surjective y
  rw [C.traceLocalEquiv_right] at hy
  have ht : t ∈ leviPreimage B σ := by
    change t.right ∈ B.leviSubgroup _
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro i j hij
    rw [hy,← kpAdelicGLEval_kpNumberFieldAdelicProjection, kpAdelicGLEval_apply_val,
      B.apply_eq_zero_of_mem_leviSubgroup (show P x.val ∈ B.leviSubgroup _ from x.property) hij,map_zero]
    rfl
  let u : leviPreimage B σ := ⟨t,ht⟩
  have hj (g : leviPreimage B σ) : (J g).val =
      C.datum.localEmbedding (.inl v) (C.traceLocalEquiv v g.val) := C.traceLocalEquiv_embedding v g.val
  have he' : x.val = z * (J u).val := by rw [hj]; exact he
  have hzM : z ∈ M := by
    rw [eq_mul_inv_of_mul_eq he'.symm]
    exact (M).mul_mem x.property ((M).inv_mem (J u).property)
  refine ⟨⟨z,hzM⟩,?_,u,Subtype.ext he'⟩
  intro g
  apply Subtype.ext
  change z * (J g).val = (J g).val * z
  rw [hj]
  exact (show Commute _ z from C.datum.mem_localCommutant.mp hz _).symm.eq

/-- Nonvanishing of the local fixed space on the restricted representation. -/
def HasLeviFixed (π : M →* (E →L[ℂ] E)) : Prop := fixedSpace (π.comp J) U ≠ ⊥

theorem eventually_leviFixed [CompleteSpace E] [Nontrivial E]
    (ρ : Representation ℂ M E) (hn : ∀ m x, ‖ρ m x‖ = ‖x‖)
    (hc : letI := C.topology; letI := C.datum.adelicTopology; ∀ x, Continuous fun m => ρ m x) :
    ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
      C.HasLeviFixed w hw B (boundedAction ρ hn) := by
  let := C.topology
  let := C.datum.adelicTopology
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hp := norm_pos_iff.mpr hx
  have hN : {g : M | ‖ρ g x - x‖ < ‖x‖ / 2} ∈ 𝓝 (1 : M) := by
    apply (isOpen_lt ((hc x).sub continuous_const).norm continuous_const).mem_nhds
    change ‖ρ 1 x - x‖ < ‖x‖ / 2
    rw [map_one]
    change ‖x - x‖ < ‖x‖ / 2
    rw [sub_self,norm_zero]
    exact half_pos hp
  obtain ⟨V,hV,hVN⟩ := (mem_nhds_subtype _ _ _).mp hN
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually (eventually_liftedLevel_mem C.datum hV)] with w hw ht
  refine RestrictedFactor.fixed_of_small _ (fun g => inner_map_map_of_norm hn
    (C.twistedLeviEmbedding w B g)) _ x hp ?_
  intro g hg
  apply hVN (a := C.twistedLeviEmbedding w B g)
  change C.twistedEmbedding w g.val ∈ V
  rw [twistedEmbedding, C.traceLocalEquiv_embedding]
  exact hw _ ((C.traceLocalEquiv_level w ht g.val).mpr hg)

/-- Existence of a genuine unitary local model with a fixed line at the tame Levi level. -/
def HasSphericalLeviModel (ξ : Representation ℂ M E) (Z : Submodule ℂ E) : Prop :=
  letI := (D).topology
  ∃ Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) εv,
    HasUnitaryLocalModel Y.obj.representation (ξ.comp J) Z ∧
    Module.finrank ℂ (fixedVectors Y.obj.representation U) = 1

set_option maxHeartbeats 260000 in
theorem sphericalLeviModel {Z : Submodule ℂ E} [CompleteSpace Z]
    (ξ : Representation ℂ M E) (ρ : Representation ℂ M Z) (hn : ∀ m x, ‖ρ m x‖ = ‖x‖)
    (hi : IsIrreducibleAction ρ) (he : ∀ m x, (ρ m x).val = ξ m x.val)
    (hu : ∀ m x, ‖ξ m x‖ = ‖x‖)
    (hg : ∀ a x, ρ (coveredLeviCoefficient P B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) a) x = (C.ε.val a : ℂ) • x)
    (hs : C.HasLocalLeviScalars v hv B (boundedAction ρ hn))
    (hf : C.HasLeviFixed v hv B (boundedAction ρ hn)) : C.HasSphericalLeviModel v hv B ξ Z := by
  let := (D).topology
  let L := (kpLiftOpenSubgroup σ D).comap (leviPreimage B σ).subtype continuous_subtype_val
  have hl : IsCompact (L : Set (leviPreimage B σ)) :=
    (kpParabolicTriple σ D (kpFinitePlace_natCast_ne_zero v) B).closed_M.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv))
  refine exists_sphericalModel (K := L) (j := J) (ρ := ρ) (ξ := ξ) (leviPreimageCoefficientInclusion B σ) εv hn hi
    (C.twistedLeviEmbedding_factor v B) he hu ?_
    (leviPreimage_isAdmissible_of_isIrreducible σ D (kpFinitePlace_natCast_ne_zero v) B) hl hs hf
  intro a x
  exact (congrArg (fun g => ρ g x) (C.twistedLeviEmbedding_coefficient v B a)).trans (hg _ x)

namespace LeviSummand
variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
local notation "L" => kpLeviShape l hs
local notation "Λ" => C.coveredLeviAutomorphicSubgroup L

set_option maxHeartbeats 230000 in
/-- At almost every tame place a genuine irreducible summand of the Levi
quotient admits an irreducible spherical local model with dense images. -/
theorem sphericalModels (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hk : 0 < k) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
    let R := Q.2.2.val
    ∀ᶠ w : Global.FinitePlace K in cofinite, ∀ hw : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n,
      C.HasSphericalLeviModel w hw L (blockQuotientL2Action R.ν R.hν) S.val := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have := S.completeSpace
  have := S.nontrivial
  let R := Q.2.2.val
  refine ((S.leviScalars h1 hr hk).and (C.eventually_leviFixed L S.action S.norm_action
    S.continuous_action)).mono ?_
  rintro w ⟨hs',hf⟩ hw
  exact C.sphericalLeviModel w hw L (Z := S.val) (blockQuotientL2Action R.ν R.hν) S.action S.norm_action
    S.irreducible_action (fun _ _ => rfl) (fun g x => Lp.norm_compMeasurePreserving x (R.hν g))
    S.action_coefficient (hs' hw) (hf hw)

end LeviSummand
end Langlands.KazhdanPatterson.KPTraceCoverData
