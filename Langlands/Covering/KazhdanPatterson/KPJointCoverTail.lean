import Langlands.Covering.KazhdanPatterson.KPJointTailProjection
import Langlands.Covering.KazhdanPatterson.KPJointCoverCoordinates
import Langlands.Covering.KazhdanPatterson.KPGenuineArchKernel
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineLevelTrace

/-! # Genuine discrete compression and the outside compact product -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open private factor_coord from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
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

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2BoundedAction hν
local notation "Y" => kpFiniteAdelicCover D
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V

/-- Genuine discrete vectors before imposing any compact invariance. -/
def jointCoverBase : Submodule ℂ H := discretePart π ⊓ kpGenuineL2 ν hν C.ε.val

local notation "M" => C.jointCoverBase hν
omit hfin in
theorem jointCoverBase_closed : IsClosed (M : Set H) := by
  have hd : IsClosed (discretePart π : Set H) := Submodule.isClosed_topologicalClosure _
  have he : IsClosed (kpGenuineL2 ν hν C.ε.val : Set H) := by
    change IsClosed {x : H | ∀ a, kpL2RightTranslate ν hν (inl (D).cocycle a) x = (C.ε.val a : ℂ) • x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate ν hν _).continuous
      (continuous_id.const_smul (C.ε.val a : ℂ))
  exact hd.inter he

local instance : CompleteSpace M := (C.jointCoverBase_closed hν).completeSpace_coe

omit hfin in
theorem jointCoverBase_map (g : (D).cocycle.Extension) : ∀ x ∈ M, R g x ∈ M := by
  intro x hx
  refine ⟨discretePart_invariant π (fun b y => (kpL2RightTranslate ν hν b).norm_map y) g x hx.1,
    fun a => ?_⟩
  have he := Subgroup.mem_center_iff.mp ((D).cocycle.inl_mem_center a) g
  change π (inl (D).cocycle a) (π g x) = (C.ε.val a : ℂ) • π g x
  rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply, hx.2 a, map_smul]

/-- Right translations by the product of lifted levels away from the selected places. -/
def jointCoverTailAction : U →* H →L[ℂ] H :=
  ((R).comp (Y).subtype).comp ((C.jointCoverMap V).comp (MonoidHom.inl _ _))

local notation "τ" => C.jointCoverTailAction hν V
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "j" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "X" => kpGenuineOutsideSpace hν C.ε.val j (C.outsideLevel V hv)

include hfin hv S in
theorem continuous_jointCoverTailAction (x : H) : Continuous fun g => τ g x := by
  let : ∀ v : V, TopologicalSpace ((σ) v).Extension := fun v => (S v).topology
  have hc := continuous_kpL2RightAction_orbit hν
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj (by decide : (2:ℕ) ≠ 0) (fun a => Subtype.ext a.property) x
  exact hc.comp (continuous_subtype_val.comp ((C.proper_jointCoverMap V hv S).continuous.comp
    (continuous_id.prodMk (continuous_const (y := 1)))))

omit hfin in
private theorem tailSingle (w : W) (b : (D).liftedLevel (.inl w.val))
    (y : (kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ).Extension)
    (hy : C.traceLocalEquiv w.val y = b.val) :
    τ (Pi.mulSingle w b) = R ((j) w y) := by
  change R (C.jointCoverMap V (Pi.mulSingle w b,1)).val = _
  refine congrArg R ((C.jointCoverMap_tail_single V w b).trans ?_)
  rw [← hy]
  exact factor_coord (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ) ((D).localEmbedding (.inl w.val))
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceAdelicEmbedding_apply hζ 0 C.hc C.ρ C.hJ C.s C.hs w.val) y

include hfin S in
theorem outsideSpace_eq_jointCoverTail : X = kpJointTailSpace τ M := by
  apply Submodule.ext
  intro x
  change (x ∈ M ∧ ∀ w, ∀ b ∈ C.outsideLevel V hv w, R ((j) w b) x = x) ↔
    (x ∈ M ∧ x ∈ fixedSubspace τ)
  rw [kpJointTailFixed_iff τ x (C.continuous_jointCoverTailAction hν V hv S x)]
  refine and_congr_right fun _ => ⟨fun h w b => ?_, fun h w b hb => ?_⟩
  · obtain ⟨y,hy⟩ := (C.traceLocalEquiv w.val).surjective b.val
    have hy' : y ∈ C.outsideLevel V hv w :=
      (C.traceLocalEquiv_level w.val (hv w) y).mp (by rw [hy]; exact b.property)
    rw [C.tailSingle hν V w b y hy]
    exact h w y hy'
  · let y : (D).liftedLevel (.inl w.val) :=
      ⟨C.traceLocalEquiv w.val b, (C.traceLocalEquiv_level w.val (hv w) b).mpr hb⟩
    have he := h w y
    rw [C.tailSingle hν V w y b rfl] at he
    exact he

include hfin S in
theorem jointCoverCompression (B : H →L[ℂ] H) (hb : ∀ g : Y, Commute B (R g.val)) :
    kpGenuineOutsideCompression hν C.ε.val j (C.outsideLevel V hv) B =
      fixedProjection τ * ((M).starProjection * B * (M).starProjection) := by
  let : CompleteSpace X := (kpGenuineOutsideSpace_closed hν C.ε.val j
    (C.outsideLevel V hv)).completeSpace_coe
  exact kpJointTailSpace.compression τ M
    (fun g x => (kpL2RightTranslate ν hν (C.jointCoverMap V (g,1)).val).norm_map x)
    (fun g => C.jointCoverBase_map hν (C.jointCoverMap V (g,1)).val) B
    (fun g => hb (C.jointCoverMap V (g,1))) X (C.outsideSpace_eq_jointCoverTail hν V hv S)

end Langlands.KazhdanPatterson.KPTraceCoverData
