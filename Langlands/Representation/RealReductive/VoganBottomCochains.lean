import Langlands.Representation.RealReductive.VoganCompactCochains
import Langlands.Representation.RealReductive.VoganCompactVolume

/-! # Bottom multiplicities at the level of relative cochains -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair Coinduced
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {V : ModuleRep.{v,u,t} Q.parabolicPair}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}
local notation "B" => Q.levi.group.maximalCompact
local notation "j" => Q.levi.compactInclusion
local notation "M" => moduleRep Q V
local notation "H" => τ.module.Space →ₗ[ℂ] space Q V
local notation "C" => Q.compactCochains τ (M) Q.degree
local notation "p" => Q.compactNilTuple
local notation "E" => evaluation Q V

theorem Coinduced.evaluation_group (k : B) (x : space Q V) :
    E (groupAction Q V k x) = V.groupAction k (E x) := by
  change V.groupAction k (x.val (adjoint Q k⁻¹ 1)) = V.groupAction k (x.val 1)
  rw [adjoint_apply,map_one]

local notation "ε" => counit Q V
namespace BottomTest
variable (h : Q.HasRootGeometry γ.cartan γ.weight) (D : BottomTest γ Q μ τ h.bottomValue)
  (e : V.Space ≃ₗ[ℂ] W.Space)
  (he : ∀ k x, e (V.groupAction k x) = LinearMap.det (Q.nilAction k) • W.groupAction k (e x))

include he in
theorem eval_intertwines (F : C) (k : B) (x : μ.module.Space) :
    e (ε (F.val (p) (D.f (μ.module.groupAction k x)))) =
      W.groupAction k (e (ε (F.val (p) (D.f x)))) := by
  have ht := ((Q.mem_compactCochains_iff τ (M)).mp F.property).2 k (p) (D.f x)
  rw [Q.compactNilTuple_action,← D.twisted,LinearMap.smul_apply,map_smul,smul_smul,
    ← Q.det_nilAction] at ht
  apply smul_right_injective _ ((Group.isUnit k).map (LinearMap.det.comp Q.nilAction)).ne_zero
  change LinearMap.det (Q.nilAction k) • _ = LinearMap.det (Q.nilAction k) • _
  rw [← map_smul e,← map_smul (ε),ht]
  exact (congrArg e (evaluation_group (V := V) k (F.val (p) (D.f x)))).trans (he k _)

/-- Evaluate on the compact nilradical basis, on the twisted Levi type,
and at the unit, then remove the determinant twist. -/
def cochainEval (he : ∀ k x, e (V.groupAction k x) =
    LinearMap.det (Q.nilAction k) • W.groupAction k (e x)) : (C) →ₗ[ℂ] μ.intertwiners W where
  toFun F := (e.toLinearMap.comp ((ε).comp ((F.val (p)).comp D.f))).intertwiningMap_of_isIntertwiningMap
    _ _ (D.eval_intertwines h e he F)
  map_add' F G := by
    ext x
    change e (ε ((F.val (p) + G.val (p)) (D.f x))) = e (ε (F.val (p) (D.f x))) + e (ε (G.val (p) (D.f x)))
    rw [LinearMap.add_apply,map_add,map_add]
  map_smul' c F := by
    ext x
    change e (ε ((c • F.val (p)) (D.f x))) = c • e (ε (F.val (p) (D.f x)))
    rw [LinearMap.smul_apply,map_smul,map_smul]

theorem cochainEval_injective (hz : HasCoefficientScalar γ V (h.bottomValue + h.compactTrace)) :
    Function.Injective (D.cochainEval h e he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F hf
  apply Subtype.ext
  by_contra hn
  obtain ⟨_,x,v,hv⟩ := (h.gradedCochain F.property).exists_positive_tuple h D hz hn
  have ht : ε (F.val (p) (D.f v)) = 0 := by
    apply e.injective
    rw [map_zero]
    exact DFunLike.congr_fun hf v
  apply hv
  change ε (F.val (Q.compactNilIncl ∘ (Q.compactNilEquiv ∘ x)) (D.f v)) = 0
  rw [Q.compactNilTuple_eval,LinearMap.smul_apply,map_smul,ht,smul_zero]

/-- Extend a compact Levi intertwiner by the grading projection and the
constant part of coinduction. -/
def extendCoefficient (T : μ.intertwiners W) : H :=
  (constants Q V).comp (e.symm.toLinearMap.comp (T.toLinearMap.comp D.projection))

include he in
theorem extendCoefficient_action (T : μ.intertwiners W) (k : B) (v : τ.module.Space) :
    LinearMap.det (Q.compactNilAction k) •
      D.extendCoefficient h e T (τ.module.groupAction (j k) v) =
    groupAction Q V k (D.extendCoefficient h e T v) := by
  change LinearMap.det (Q.compactNilAction k) • constants Q V
      (e.symm (T (D.projection (τ.module.groupAction (j k) v)))) =
    groupAction Q V k (constants Q V (e.symm (T (D.projection v))))
  rw [← constants_group,← map_smul]
  apply congrArg (constants Q V)
  apply e.injective
  rw [he,map_smul,e.apply_symm_apply,e.apply_symm_apply,D.projection_equivariant h,
    map_smul,T.isIntertwining,smul_smul,Q.det_nilAction]

set_option maxHeartbeats 900000 in
theorem cochainEval_surjective : Function.Surjective (D.cochainEval h e he) := by
  intro T
  let F := h.volume.smulRight (D.extendCoefficient h e T)
  have hf : F ∈ (C) := by
    apply (Q.mem_compactCochains_iff τ (M)).mpr
    constructor
    · intro x i hi
      change h.volume x • _ = (0 : H)
      rw [h.volume_horizontal x i hi,zero_smul]
    · intro k x v
      change (h.volume (fun i => R.compactPair.ad (j k) (x i)) • D.extendCoefficient h e T)
        (τ.module.groupAction (j k) v) = groupAction Q V k ((h.volume x • D.extendCoefficient h e T) v)
      rw [h.volume_action,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
        mul_comm,mul_smul,D.extendCoefficient_action h e he]
  refine ⟨⟨F,hf⟩,?_⟩
  ext v
  change e (E ((h.volume (p) • D.extendCoefficient h e T) (D.f v))) = T v
  rw [h.volume_basis,one_smul]
  change e (E (constants Q V (e.symm (T (D.projection (D.f v)))))) = _
  rw [evaluation_constants,D.projection_f,e.apply_symm_apply]

variable (hw : γ.HasGradingScalar Q W)
  (hv : IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical W V)
include D hw hv

theorem compactCochains_eq_bot {n : ℕ} (hn : n ≠ Q.degree) :
    Q.compactCochains τ (M) n = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hf
  rw [Submodule.mem_bot]
  by_contra hF
  exact hn ((h.gradedCochain hf).exists_positive_tuple h D (h.coefficientScalar hw hv) hF).1

theorem compactCochains_equiv : Nonempty ((C) ≃ₗ[ℂ] μ.intertwiners W) := by
  have hz := h.coefficientScalar hw hv
  obtain ⟨a,ha,_⟩ := hv
  exact ⟨LinearEquiv.ofBijective (D.cochainEval h a ha)
    ⟨D.cochainEval_injective h a ha hz,D.cochainEval_surjective h a ha⟩⟩

end BottomTest
end Langlands.RealReductive.VoganThetaParabolic
