import Langlands.Representation.RealReductive.VoganCompactExtension
import Langlands.Representation.RealReductive.VoganModelIntertwiner
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # Differential of coinduction from the compact model -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup _root_.Representation Filter
open scoped TensorProduct _root_.Topology
open private RealReductiveGroup.tangent_skew_and_hasDerivAt_inv from
  Langlands.Representation.RealReductive.PairCompatibleProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "K" => R.maximalCompact
local notation "K₀" => Subgroup.connectedComponentOfOne (K)
local notation "C" => R.compactModel

namespace RealReductiveGroup
variable (R)

private theorem model_ad (k : K₀) (Y : (C).complexLieAlgebra) :
    R.compactModelComplex ((C).pairAdjoint (R.modelCompact k) Y) =
      R.compactPair.ad k.val (R.compactModelComplex Y) := by
  induction Y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul z x =>
    rw [pairAdjoint_tmul,compactModelComplex_tmul,compactModelComplex_tmul]
    apply Subtype.ext
    change z ⊗ₜ[ℝ] (R.compactModelReal ((C).maximalCompactAdjoint (R.modelCompact k) x)).val =
      z ⊗ₜ[ℝ] R.maximalCompactAdjoint k.val (R.compactModelReal x).val
    congr 1
    apply Subtype.ext
    rw [R.compactModelReal_val,coe_maximalCompactAdjoint,coe_maximalCompactAdjoint,
      R.compactModelReal_val]
    rfl

theorem modelPairLie_ad (k : K₀) (X : R.kAlgebra) :
    R.modelPairLie (R.compactPair.ad k.val X) =
      (C).compactPair.ad (R.modelCompact k) (R.modelPairLie X) := by
  apply Subtype.ext
  apply R.compactModelComplex.injective
  change R.compactModelComplex (R.compactModelComplex.symm _) =
    R.compactModelComplex ((C).pairAdjoint (R.modelCompact k) (R.compactModelComplex.symm X))
  rw [LieEquiv.apply_symm_apply,R.model_ad,LieEquiv.apply_symm_apply]

theorem lift_model_tangent {γ : ℝ → K} {X : R.kAlgebra} (h : R.IsPairTangent γ X) :
    ∃ δ : ℝ → (K₀), (C).IsPairTangent (R.modelCompact ∘ δ) (R.modelPairLie X) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (δ t).val = γ t := by
  classical
  obtain ⟨h0,Y,hx,hd⟩ := h
  have hY := (RealReductiveGroup.tangent_skew_and_hasDerivAt_inv R γ Y h0 hd).1
  have hc : ContinuousAt γ 0 := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have := moduleNormedRing_completeSpace A
    exact (Units.isOpenEmbedding_val.isEmbedding.comp
      (R.isEmbedding.comp _root_.Topology.IsEmbedding.subtypeVal)).continuousAt_iff.2 hd.continuousAt
  let δ (t : ℝ) : K₀ := if h : γ t ∈ (K₀) then ⟨γ t,h⟩ else 1
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (δ t).val = γ t := by
    filter_upwards [hc (R.isOpen_compactComponent.mem_nhds (show γ 0 ∈ (K₀) by
      rw [h0]; exact (K₀).one_mem))] with t ht
    rw [show δ t = ⟨γ t,ht⟩ from dite_eq_left ht]
  have hz : δ 0 = 1 := Subtype.ext (he.self_of_nhds.trans h0)
  let Z : R.realKAlgebra := ⟨Y,hY⟩
  refine ⟨δ,⟨by rw [Function.comp_apply,hz,map_one], (R.modelRealK Z).val,?_,?_⟩,he⟩
  · rw [show X = R.compactTmul 1 Z from Subtype.ext hx,modelPairLie_tmul]
    rfl
  · change HasDerivAt (fun t => (R.toUnits ((δ t).val.val) : A)) Y.val 0
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with t ht
    rw [ht]

end RealReductiveGroup
namespace CompactExtension
set_option maxHeartbeats 1200000
variable (R)
variable (τ : VoganCompactType.{u,v,w} R.compactModel)
def modelAction : Representation ℂ (K₀) τ.module.Space :=
  τ.module.groupAction.comp R.modelCompact

local notation "θ" => modelAction R τ
local notation "F" => coindV (k := ℂ) (A := τ.module.Space) (Subgroup.subtype (K₀)) (θ)
local notation "σ" => coind (k := ℂ) (B := τ.module.Space) (Subgroup.subtype (K₀)) (θ)
def modelDifferential : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ τ.module.Space :=
  τ.module.lieAction.comp R.modelPairLie

local notation "d" => modelDifferential R τ

theorem finite_model : FiniteDimensional ℂ (F) := by
  let := τ.finite
  let : CompactSpace (K) := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have := Subgroup.quotient_finite_of_isOpen (K₀) R.isOpen_compactComponent
  exact finite (θ)

theorem covariance (X : R.kAlgebra) (f : F) :
    (fun k => (d) (R.compactPair.ad k X) (f.val k)) ∈ (F) := by
  intro s k
  change (d) (R.compactPair.ad (s.val * k) X) (f.val ((K₀).subtype s * k)) = _
  rw [f.property s k,map_mul,Module.End.mul_apply]
  let Y := R.compactPair.ad k X
  have had := congrArg τ.module.lieAction (R.modelPairLie_ad s Y)
  exact (LinearMap.congr_fun had ((θ) s (f.val k))).trans
    (τ.module.isGKModule.2.2.2 (R.modelCompact s) (R.modelPairLie Y) (f.val k)).symm

/-- The coinduced Lie action at a point `k` uses the differential at `Ad(k) X`. -/
def differential : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (F) where
  toFun X := {
    toFun := fun f => ⟨_,covariance R τ X f⟩
    map_add' := fun f g => Subtype.ext (funext fun k => map_add ((d) (R.compactPair.ad k X))
      (f.val k) (g.val k))
    map_smul' := fun c f => Subtype.ext (funext fun k => map_smul ((d) (R.compactPair.ad k X))
      c (f.val k)) }
  map_add' X Y := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun k => ?_)
    change (d) (R.compactPair.ad k (X + Y)) (f.val k) =
      (d) (R.compactPair.ad k X) (f.val k) + (d) (R.compactPair.ad k Y) (f.val k)
    rw [map_add,map_add,LinearMap.add_apply]
  map_smul' c X := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun k => ?_)
    change (d) (R.compactPair.ad k (c • X)) (f.val k) = c • (d) (R.compactPair.ad k X) (f.val k)
    rw [map_smul,map_smul,LinearMap.smul_apply]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun k => ?_)
    change (d) (R.compactPair.ad k ⁅X,Y⁆) (f.val k) =
      ⁅(d) (R.compactPair.ad k X),(d) (R.compactPair.ad k Y)⁆ (f.val k)
    exact LinearMap.congr_fun ((congrArg (d) (R.compactPair.ad_lie k X Y)).trans
      ((d).map_lie _ _)) (f.val k)

theorem differential_eval (γ : ℝ → K) (X : R.kAlgebra) (h : R.IsPairTangent γ X)
    (f : F) (k : K) (l : Module.Dual ℂ τ.module.Space) :
    HasDerivAt (fun t => l (f.val (k * γ t))) (l ((d) (R.compactPair.ad k X) (f.val k))) 0 := by
  have ht : R.IsPairTangent (fun t => k * γ t * k⁻¹) (R.compactPair.ad k X) :=
    R.harishChandraPair_isCompatible.tangent_conj γ X h k
  obtain ⟨δ,hδ,he⟩ := R.lift_model_tangent ht
  refine (τ.module.isGKModule.2.2.1 _ _ hδ (f.val k) l).congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  have hf : f.val ((δ t).val * k) = τ.module.groupAction ((R.modelCompact ∘ δ) t) (f.val k) :=
    f.property (δ t) k
  rw [ht,inv_mul_cancel_right] at hf
  exact congrArg l hf

theorem compatible : R.compactPair.IsGKModule (σ) (differential R τ) := by
  let := finite_model R τ
  refine ⟨fun _ => by unfold FiniteVectors.IsFiniteVector; infer_instance,
    continuous (θ) R.isOpen_compactComponent (fun v l =>
      (τ.module.isGKModule.2.1 v l).comp R.continuous_modelCompact),?_,?_⟩
  · intro γ X h f l
    refine dual_induction (θ) (fun a => HasDerivAt (fun t => a ((σ) (γ t) f))
      (a (differential R τ X f)) 0) (differential_eval R τ γ X h f)
      (hasDerivAt_const _ _) (fun _ _ a b => a.add b) (fun c _ a => a.const_smul c) l
  · intro k X f
    refine Subtype.ext (funext fun a => ?_)
    change (d) (R.compactPair.ad (a * k) X) (f.val (a * k)) =
      (d) (R.compactPair.ad a (R.compactPair.ad k X)) (f.val (a * k))
    rw [map_mul,Module.End.mul_apply]

/-- Coinduction of a compact model type to the ambient compact pair. -/
def moduleRep : Langlands.Archimedean.HarishChandraPair.ModuleRep.{v,u,max v w} R.compactPair where
  Space := F
  groupAction := σ
  lieAction := differential R τ
  isGKModule := compatible R τ

end CompactExtension
end Langlands.RealReductive
