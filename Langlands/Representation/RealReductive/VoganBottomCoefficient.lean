import Langlands.Representation.RealReductive.VoganBottomProjection
import Langlands.Representation.RealReductive.VoganCoinducedGrading

/-! # Extremal coefficients for standard induction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open VoganLieResolution Langlands.Archimedean.HarishChandraPair Coinduced
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {V : ModuleRep.{v,u,t} Q.parabolicPair}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}
local notation "Z" => γ.compactGradingPoint
local notation "π" => lieAction Q V
local notation "σ" => τ.module.lieAction

namespace HasRootGeometry
variable (h : Q.HasRootGeometry γ.cartan γ.weight)

/-- The grading trace on the compact part of the nilradical. -/
def compactTrace : ℂ :=
  LinearMap.trace ℂ _ (Q.compactNilAd (h.compactLift (lie_self (Z))).choose)

theorem compactTrace_eq {Y : Q.levi.group.kAlgebra} (hy : Q.compactLieInclusion Y = Z) :
    h.compactTrace = LinearMap.trace ℂ _ (Q.compactNilAd Y) := by
  unfold compactTrace
  rw [Q.compactLieInclusion_injective ((h.compactLift (lie_self (Z))).choose_spec.trans hy.symm)]

theorem compactTrace_re {I : Type} [Fintype I] {b : Module.Basis I ℂ R.kAlgebra}
    {d : I → ℝ} (hd : IsRealAdBasis (Z) b d) : h.compactTrace.re = positiveGradeTrace d d := by
  obtain ⟨Y,hy⟩ := h.compactLift (lie_self (Z))
  rw [h.compactTrace_eq hy]
  exact hd.trace_positive hd Q.compactNilSpace.subtype Subtype.val_injective
    (by rw [Submodule.range_subtype,h.compactNil_eq_positive]) (Q.compactNilAd Y)
    (by intro y; rw [← hy]; rfl)

theorem coefficientScalar (hw : γ.HasGradingScalar Q W)
    (hv : IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical W V) :
    HasCoefficientScalar γ V (h.bottomValue + h.compactTrace) := by
  obtain ⟨Y,hy⟩ := h.compactLift (lie_self (Z))
  have ht : determinantDifferential Q.nilradical (Q.leviToLie Y.val)
      (Q.lie_mem_nilradical _) = LinearMap.trace ℂ _ (Q.nilradicalAd Y.val) :=
    Q.nilDifferential_levi Y.val
  obtain ⟨e,_,he⟩ := hv
  have hs (x : V.Space) : V.lieAction (Q.leviToLie Y.val) x =
      (h.bottomValue + h.compactTrace) • x := by
    apply e.injective
    rw [he,Q.projection_leviToLie,hw Y hy,ht,Q.nilradical_trace_split,map_smul,
      h.bottomValue_eq Y hy,h.compactTrace_eq hy,← add_smul,add_comm (LinearMap.trace ℂ _ _),
      add_assoc]
  intro f
  have hq : (Q.leviToLie Y.val).val = (Z).val := congrArg Subtype.val hy
  rw [← hq,← hs]
  change f.val (1 * UniversalEnvelopingAlgebra.ι ℂ (Q.leviToLie Y.val).val) =
    V.lieAction (Q.leviToLie Y.val) (f.val 1)
  rw [one_mul]
  simpa only [mul_one] using (mem_algebraic_iff Q V _).mp f.property.1 (Q.leviToLie Y.val) 1

end HasRootGeometry

/-- A linear map shifting the grading by the scalar `c`. Fixing a homogeneous
exterior argument of a relative cochain gives such a map. -/
def IsGradingShift (γ : VoganCharacterData R) (τ : VoganCompactType.{u,v,0} R)
    (V : ModuleRep.{v,u,t} Q.parabolicPair) (c : ℂ) (F : τ.module.Space →ₗ[ℂ] space Q V) : Prop :=
  ∀ x, lieAction Q V γ.compactGradingPoint.val (F x) =
    F (τ.module.lieAction γ.compactGradingPoint x) + c • F x

namespace IsGradingShift
variable {c : ℂ} {F : τ.module.Space →ₗ[ℂ] space Q V} (hf : IsGradingShift γ τ V c F)
  (h : Q.HasRootGeometry γ.cartan γ.weight) (D : BottomTest γ Q μ τ h.bottomValue)
  (hz : HasCoefficientScalar γ V (h.bottomValue + h.compactTrace))
include hf

theorem eigen {x : τ.module.Space} {a : ℂ} (hx : x ∈ (σ (Z)).eigenspace a) :
    π (Z).val (F x) = (a + c) • F x := by
  rw [hf,Module.End.mem_eigenspace_iff.mp hx,map_smul,add_smul]

include hz in
theorem map_lower (hc : c.re ≤ h.compactTrace.re) {x : τ.module.Space}
    (hx : x ∈ lowerSpectrum (σ (Z)) h.bottomValue.re) : F x = 0 := by
  unfold lowerSpectrum at hx
  induction hx using Submodule.iSup_induction' with
  | mem a y hy =>
    apply hz.lower_eq_zero h
    have ha : (a.val + c).re < (h.bottomValue + h.compactTrace).re := by
      rw [Complex.add_re,Complex.add_re]; exact add_lt_add_of_lt_of_le a.property hc
    exact Submodule.mem_iSup_of_mem (⟨_,ha⟩ : {z : ℂ // z.re < _})
      (Module.End.mem_eigenspace_iff.mpr (hf.eigen hy))
  | zero => rw [map_zero]
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,zero_add]

set_option maxHeartbeats 600000 in
include hz D in
theorem apply_eq (hc : c.re ≤ h.compactTrace.re) (v : τ.module.Space) :
    F v = constants Q V (evaluation Q V (F (D.f (D.projection v)))) := by
  obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (D.spans.ge (show v ∈ (⊤ : Submodule ℂ τ.module.Space) from trivial))
  rw [map_add,hf.map_lower h hz hc hy,add_zero,map_add,D.projection_f,D.projection_lower hy,add_zero]
  have hm : D.f x ∈ (σ (Z)).eigenspace h.bottomValue := by rw [D.top]; exact ⟨x,rfl⟩
  exact hz.eq_constants h (a := h.bottomValue + c) (by rw [Complex.add_re,Complex.add_re]; exact add_le_add le_rfl hc)
    (hf.eigen hm)

set_option maxHeartbeats 600000 in
include hz D in
theorem zero_of_lt (hc : c.re < h.compactTrace.re) (v : τ.module.Space) : F v = 0 := by
  obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (D.spans.ge (show v ∈ (⊤ : Submodule ℂ τ.module.Space) from trivial))
  rw [map_add,hf.map_lower h hz hc.le hy,add_zero]
  have hm : D.f x ∈ (σ (Z)).eigenspace h.bottomValue := by rw [D.top]; exact ⟨x,rfl⟩
  apply hz.lower_eq_zero h
  have ha : (h.bottomValue + c).re < (h.bottomValue + h.compactTrace).re := by
    rw [Complex.add_re,Complex.add_re]; exact add_lt_add_right hc _
  exact Submodule.mem_iSup_of_mem (⟨_,ha⟩ : {z : ℂ // z.re < _})
    (Module.End.mem_eigenspace_iff.mpr (hf.eigen hm))

end IsGradingShift
end Langlands.RealReductive.VoganThetaParabolic
