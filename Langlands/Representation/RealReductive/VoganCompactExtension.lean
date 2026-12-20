import Langlands.Representation.RealReductive.VoganCompactModel
import Mathlib.RepresentationTheory.Coinduced

/-! # Coinduction from the compact identity component -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Representation _root_.Topology
open private RealReductiveGroup.maximalCompactModel from Langlands.Representation.RealReductive.VoganCompactModel
universe u v w

namespace CompactExtension
variable {J : Type v} [Group J] {H : Subgroup J} {V : Type w} [AddCommGroup V]
  [Module ℂ V] (θ : Representation ℂ H V)
local notation "W" => coindV H.subtype θ

theorem finite [FiniteDimensional ℂ V] [Finite (J ⧸ H)] : FiniteDimensional ℂ (W) := by
  let e : (W) →ₗ[ℂ] (J ⧸ H → V) := LinearMap.pi fun q =>
    (LinearMap.proj q.out⁻¹).comp (W).subtype
  apply FiniteDimensional.of_injective e
  intro f g he
  apply Subtype.ext
  funext k
  let q : J ⧸ H := ↑k⁻¹
  have hk : k * q.out ∈ H := by
    have h : (↑k⁻¹ : J ⧸ H) = ↑q.out := (Quotient.out_eq' q).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp h
  have hc (a : W) : a.val k = θ ⟨_,hk⟩ (a.val q.out⁻¹) := by
    simpa only [Subgroup.coe_subtype,mul_inv_cancel_right] using a.property ⟨_,hk⟩ q.out⁻¹
  rw [hc f,hc g,show f.val q.out⁻¹ = g.val q.out⁻¹ from congrFun he q]

/-- Test a coinduced function by a linear functional at one point. -/
def test (k : J) (l : Module.Dual ℂ V) : Module.Dual ℂ (W) :=
  l.comp ((LinearMap.proj k).comp (W).subtype)

theorem dual_induction [FiniteDimensional ℂ (W)] (P : Module.Dual ℂ (W) → Prop)
    (he : ∀ k l, P (test θ k l)) (hz : P 0) (ha : ∀ l m, P l → P m → P (l + m))
    (hs : ∀ c : ℂ, ∀ l, P l → P (c • l)) (l : Module.Dual ℂ (W)) : P l := by
  let T : Submodule ℂ (Module.Dual ℂ (W)) := {
    carrier := {l | P l}
    add_mem' := fun h g => ha _ _ h g
    zero_mem' := hz
    smul_mem' := fun c _ h => hs c _ h }
  have hb : T.dualAnnihilator = ⊥ := by
    refine le_antisymm (fun φ hφ => ?_) bot_le
    obtain ⟨f,rfl⟩ := (Module.evalEquiv ℂ (W)).surjective φ
    have hf : f = 0 := by
      apply Subtype.ext
      funext k
      change f.val k = 0
      rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro ψ
      exact (Submodule.mem_dualAnnihilator _).mp hφ (test θ k ψ) (he _ _)
    rw [hf,map_zero]
    exact Submodule.zero_mem _
  have ht : T = ⊤ := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq («W» := T),hb]
    ext
    simp
  exact show l ∈ T by rw [ht]; trivial

variable [TopologicalSpace J] [IsTopologicalGroup J]

theorem continuous_eval (ho : IsOpen (H : Set J))
    (hc : ∀ v (l : Module.Dual ℂ V), Continuous fun k : H => l (θ k v))
    (f : W) (l : Module.Dual ℂ V) : Continuous fun k => l (f.val k) := by
  rw [continuous_iff_continuousAt]
  intro k
  have he : IsOpenEmbedding (fun x : H => (x : J) * k) :=
    (Homeomorph.mulRight k).isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
  have hh := (he.continuousAt_iff (g := fun a => l (f.val a)) (x := 1)).mp (by
    change ContinuousAt (fun x : H => l (f.val (H.subtype x * k))) 1
    have hf : ∀ x y, f.val (H.subtype x * y) = θ x (f.val y) := f.property
    simp only [hf]
    exact (hc _ _).continuousAt)
  simpa only [OneMemClass.coe_one,one_mul] using hh

theorem continuous [FiniteDimensional ℂ (W)] (ho : IsOpen (H : Set J))
    (hc : ∀ v (l : Module.Dual ℂ V), Continuous fun k : H => l (θ k v))
    (f : W) (l : Module.Dual ℂ (W)) : Continuous fun k => l (coind H.subtype θ k f) := by
  refine dual_induction θ (fun a => Continuous fun k => a (coind H.subtype θ k f))
    (fun k a => ?_) continuous_const (fun _ _ h g => h.add g) (fun c _ h => continuous_const.smul h) l
  exact (continuous_eval θ ho hc f a).comp (continuous_const.mul continuous_id)

end CompactExtension
namespace RealReductiveGroup
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
local notation "K" => R.maximalCompact
local notation "K₀" => Subgroup.connectedComponentOfOne (K)
local notation "C" => R.compactModel

theorem isOpen_compactComponent : IsOpen ((K₀) : Set (K)) :=
  (RealReductiveGroup.maximalCompactModel R).isOpen_connectedComponentOfOne

/-- The identity component maps to the whole maximal compact of its reductive model. -/
def modelCompact : (K₀) →* (C).maximalCompact where
  toFun k := ⟨k,by rw [R.compactModel_maximalCompact]; trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_modelCompact : Continuous R.modelCompact :=
  continuous_id.subtype_mk _

end RealReductiveGroup
end Langlands.RealReductive
