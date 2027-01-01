import Langlands.Endoscopy.Weighted.InertiaTransportLimit
import Langlands.Endoscopy.Weighted.IntegralPositionClass
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Lie.SemisimpleCentralizerSmooth

/-! # Unramified integral transitivity from ramified transporters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F

namespace GeometricLie
attribute [local instance] GeometricLie.normed GeometricLie.pointTopology

/-- A geometric integral transporter over the unramified field with the exceptional
root value adjoined, expressed by its inertia stabilizer. -/
structure RamifiedTransport (M : IntegralModel ↥𝒪[F] F G) (Q : RamifiedRootStage F)
    (y x : Space G) (k : Points Ω G) : Prop where
  integral : k ∈ modelPoints M
  kernel : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • k = k
  action : k • (extend Ω G y).val = (extend Ω G x).val

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

theorem isClosed_extend_stabilizer (x : Space G) :
    IsClosed (stabilizer (Points Ω G) (extend Ω G x).val : Set (Points Ω G)) := by
  obtain ⟨H, j, hj, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable G x.toMul
  have : IsClosedImmersion j.hom.hom.left := hcl
  have : IsAffine H.X.left := by
    have : IsAffineHom H.X.hom := by rw [← Over.w j.hom.hom]; infer_instance
    exact isAffine_of_isAffineHom H.X.hom
  have he : (stabilizer (Points Ω G) (extend Ω G x).val : Set (Points Ω G)) =
      Set.range (H.affinePointsTarget j (CommAlgCat.of F Ω)) := by
    ext g
    refine (Lie.mem_elementCentralizer_adjoint_iff (A := Ω) G x.toMul g).symm.trans ?_
    rw [← hj.2, SubgroupFunctor.mem_range]
    rfl
  rw [he]
  exact (H.isClosedEmbedding_affinePointsTarget G (CommAlgCat.of F Ω) j).isClosed_range

private local instance affineL : IsAffineHom (baseChanged F (L) G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

variable {M : IntegralModel ↥𝒪[F] F G} {Q : RamifiedRootStage F} {x y : Space G}

/-- The correcting factor in the geometric stabilizer preserves the action,
so the resulting integral point descends with its transporter equation. -/
theorem RamifiedTransport.descend {k : Points Ω G} (h : RamifiedTransport M Q y x k)
    (p : ℕ) [CharP F p] (hp : Odd p) :
    ∃ a ∈ M.baseChangeUnramified.integralPoints,
      a • RationalLie.extend (L) y = RationalLie.extend (L) x := by
  have hh (τ : Gal(Ω/F)) (_ : τ ∈ separableInertia F) :
      k * (τ • k)⁻¹ ∈ stabilizer (Points Ω G) (extend Ω G x).val := by
    have ht := congrArg (fun z => τ • z) h.action
    rw [smul_distrib_smul, (extend Ω G y).property τ, (extend Ω G x).property τ] at ht
    rw [mem_stabilizer_iff, mul_smul, ← ht, inv_smul_smul, h.action, ht]
  obtain ⟨c, hc, hst, hf⟩ := exists_fixed_mul M Q p hp h.integral h.kernel _
    (isClosed_extend_stabilizer x) hh
  obtain ⟨a, ha⟩ := exists_unramified_towerPoint hf
  refine ⟨a, (towerPoint_mem_modelPoints_iff M a).mp ?_, (towerPoint_action_iff x y a).mpr ?_⟩
  · rw [ha]
    exact mul_mem hc h.integral
  · rw [ha, mul_smul, h.action]
    exact mem_stabilizer_iff.mp hst

theorem unramifiedIntegralOrbit_of_ramified (p : ℕ) [CharP F p] (hp : Odd p)
    (hy : y ∈ RationalLie.lattice M)
    (h : ∀ x ∈ RationalLie.lattice M, GeometricConjugate y x → ∃ k, RamifiedTransport M Q y x k) :
    UnramifiedIntegralOrbit M y := by
  refine ⟨hy, fun x hx he => ?_⟩
  obtain ⟨k, hk⟩ := h x hx he
  exact hk.descend p hp

end GeometricLie
end Langlands.Endoscopy.Weighted
