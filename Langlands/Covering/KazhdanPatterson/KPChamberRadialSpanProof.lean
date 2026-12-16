import Langlands.Covering.KazhdanPatterson.KPChamberRadialSpanStatement
import Langlands.Covering.CentralCoverStandardConstantTermComposition
import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Analysis.FiniteRadialSpanProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors

variable {C}

private theorem TraceSmooth.translateGrowth :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ {N : ℕ} {f : Q → ℂ}, C.TraceSmooth N f → ∀ u : E,
      C.TraceSmooth N (f ∘ LeftCosetSpace.rightTranslate Δ u) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  rintro N f ⟨hf, hsm, hg⟩ u
  refine ⟨hf.comp (LeftCosetSpace.continuous_rightTranslate Δ u), hsm.rightTranslate cov u, ?_⟩
  intro D
  let D' := adelicEnvelopingConjugation K S hs (infinite K S (π u))⁻¹ D
  obtain ⟨b,hb,hbound⟩ := hg D'
  have hu := (zero_le_one.trans (one_le_adelicHeight K S ρ (Nat.succ_pos r) (π u)))
  refine ⟨b * adelicHeight K S ρ (π u) ^ N, mul_nonneg hb (pow_nonneg hu _), fun e => ?_⟩
  have he := coverEnvelopingValue_rightTranslate hc cov hsm D' u e
  unfold D' at he
  rw [adelicEnvelopingConjugation_apply_inv] at he
  change ‖coverEnvelopingValue hc (hsm.rightTranslate cov u) D e‖ ≤ _
  rw [he]
  apply (hbound (e * u)).trans
  rw [map_mul, mul_assoc, mul_comm (_ ^ N), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (one_le_adelicHeight K S ρ (Nat.succ_pos r) _))
    (adelicHeight_mul_le K S ρ (Nat.succ_pos r) _ _) _) hb

private theorem TraceChamber.continuous_translate (H : C.TraceChamber) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ {N : ℕ} {f : Q → ℂ}, C.TraceSmooth N f → ∀ x : Q,
      Continuous (fun u : E => H.mainTerm (f ∘ LeftCosetSpace.rightTranslate Δ u) x) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  rintro N f ⟨_, hsm, _⟩ x
  have hi : IsLeftInvariantUnder (σ).range (f ∘ q) := by
    rw [range_kpCoverRationalLift C.datum C.rationalLift]
    intro y hy z
    exact congrArg f (LeftCosetSpace.mk_subgroup_mul Δ
      ⟨y, (le_sup_right : C.rationalLift.range ≤ Δ) hy⟩ z)
  unfold mainTerm
  cases H.root x with
  | none => exact continuous_const
  | some α =>
    let J := H.P.omitSimpleRoot α.val
    have hct := H.lifts.continuous_constantTerm J hsm.1 (by
      rintro _ ⟨y, rfl⟩ z
      exact hi _ ⟨_, rfl⟩ z)
    apply (hct.comp (continuous_const (y := H.rep x) |>.mul continuous_id)).congr
    intro u
    simp only [Function.comp_apply, Option.elim_some, J,
      CoverStandardRadicalLifts.constantTerm, coverQuotientConstantTerm,
      LeftCosetSpace.rightTranslate_mk, mul_assoc]
    rfl

end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Global Langlands.Analysis Langlands.QuotientIntegration KPTraceCoverData
attribute [local instance] trivialCoefficientAction

theorem kpChamberRadialSpan : KPChamberRadialSpanStatement := by
  intro K _ _ n _ hζ r c C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let E := C.datum.cocycle.Extension
  let Q := KPAutomorphicQuotient C.datum C.rationalLift
  let Δ := kpAutomorphicSubgroup C.datum C.rationalLift
  dsimp only
  intro ν hν _ H I f t S hS ht hf hdim
  let a (i : I) (x : Q) (y : E) :=
    H.mainTerm (f i ∘ LeftCosetSpace.rightTranslate Δ ((t x)⁻¹ * y)) x
  have hcont (i : I) (x : Q) : Continuous (a i x) := by
    obtain ⟨_, hsm⟩ := (hf i).2
    exact (H.continuous_translate hsm x).comp (continuous_const.mul continuous_id)
  have htrans (i : I) (u : E) : ∃ (F : Q → ℂ) (b : ℝ), Continuous F ∧ MemLp F 2 ν ∧
      ∀ x, ‖a i x (t x * u)‖ ≤ b + ‖F x‖ := by
    obtain ⟨hlp, _, hsm⟩ := hf i
    have hu := hsm.translateGrowth u
    obtain ⟨b, _, hb⟩ := H.bounded_sub_mainTerm hu
    refine ⟨_, b, hu.1, hlp.comp_measurePreserving (hν u), fun x => ?_⟩
    unfold a
    rw [inv_mul_cancel_left]
    have hx := hb x
    rw [norm_sub_rev] at hx
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hx _)
  obtain ⟨g,hg,hg2,hg1,hbound⟩ := finiteRadialSpan Q ν Q I E a id t S hS ht hcont hdim htrans
  refine ⟨g,hg,hg2,hg1,fun i => ?_⟩
  obtain ⟨B,hB,hb⟩ := hbound i S hS
  refine ⟨B,hB,fun x => ?_⟩
  simpa only [a, id_eq, inv_mul_cancel, show LeftCosetSpace.rightTranslate Δ 1 = id from
    funext (LeftCosetSpace.rightTranslate_one Δ), Function.comp_id]
    using hb x (t x) (ht x)

end Langlands.KazhdanPatterson
