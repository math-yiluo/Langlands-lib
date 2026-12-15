import Langlands.Representation.RealReductive.VoganTransferDeterminant
import Langlands.Representation.RealReductive.VoganCompactWeights
import Langlands.Representation.RealReductive.VoganCompactQuotients

/-! # Differentiating a twisted compact intertwiner -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped TensorProduct
open Langlands.Archimedean.HarishChandraPair
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {C : VoganCartan R}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} {τ : VoganCompactType.{u,v,w'} R}

namespace VoganThetaParabolic

/-- Compact intertwining with the determinant twist on the source. -/
def IsTwistedIntertwiner (Q : VoganThetaParabolic R)
    (μ : VoganCompactType.{u,v,w} Q.levi.group) (τ : VoganCompactType.{u,v,w'} R)
    (f : μ.module.Space →ₗ[ℂ] τ.module.Space) : Prop :=
  ∀ k x, Q.transferDeterminant k • f (μ.module.groupAction k x) =
    τ.module.groupAction (Q.levi.compactInclusion k) (f x)

variable {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hf : Q.IsTwistedIntertwiner μ τ f)
include hf

theorem IsTwistedIntertwiner.injective (hn : f ≠ 0) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  refine (μ.group_irreducible _ ?_).resolve_right (mt LinearMap.ker_eq_top.mp hn)
  intro k x hx
  have he := hf k x
  rw [LinearMap.mem_ker.mp hx,map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left ((Group.isUnit k).map Q.transferDeterminant).ne_zero

theorem IsTwistedIntertwiner.lie (Y : Q.levi.group.kAlgebra) (x : μ.module.Space) :
    τ.module.lieAction (Q.compactLieInclusion Y) (f x) =
      f (μ.module.lieAction Y x) + Q.transferTrace Y • f x := by
  have hr (X : Q.levi.group.realKAlgebra) :
      τ.module.lieAction (Q.compactLieInclusion (Q.levi.group.compactTmul 1 X)) (f x) =
      f (μ.module.lieAction (Q.levi.group.compactTmul 1 X) x) +
        Q.transferTrace (Q.levi.group.compactTmul 1 X) • f x := by
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero,map_add,map_smul,smul_eq_mul,add_comm]
    have hd := (Q.hasDerivAt_transferDeterminant X).fun_mul
      (μ.hasDerivAt_compactCoefficient X x (l.comp f) 0)
    have hg := τ.hasDerivAt_compactCoefficient (Q.realCompactInclusion X) (f x) l 0
    have he (t : ℝ) : Q.transferDeterminant (Q.levi.group.maximalCompactOneParameter X.property t) *
        l (f (μ.module.groupAction (Q.levi.group.maximalCompactOneParameter X.property t) x)) =
          l (τ.module.groupAction (R.maximalCompactOneParameter
            (Q.realCompactInclusion X).property t) (f x)) := by
      rw [← smul_eq_mul,← map_smul,hf,compactInclusion_oneParameter]
    simp only [LinearMap.comp_apply, he,
      (Q.levi.group.isPairTangent_maximalCompactOneParameter X.property).1,
      (R.isPairTangent_maximalCompactOneParameter (Q.realCompactInclusion X).property).1,
      map_one, Module.End.one_apply, one_mul] at hd hg
    exact hg.unique hd
  have hi (X : Q.levi.group.realKAlgebra) : Q.levi.group.compactTmul Complex.I X =
      Complex.I • Q.levi.group.compactTmul 1 X := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] (X : Q.levi.group.lieAlgebra) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (X : Q.levi.group.lieAlgebra))
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [Q.levi.group.compactCoefficient_decomposition Y,hi]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hr,smul_add,add_smul,
    smul_eq_mul, mul_smul]
  abel

end VoganThetaParabolic

namespace VoganCompactTransfer
variable (D : VoganCompactTransfer Q C)

/-- Addition of the nilradical determinant weight after identifying the Cartans. -/
def shiftedCompactWeight (l : Module.Dual ℂ D.leviCartan) : Module.Dual ℂ D.ambientCartan :=
  (l + Q.transferTrace.comp D.leviCartan.toSubmodule.subtype).comp D.identify.symm.toLinearMap

theorem shiftedCompactWeight_eq (l : Module.Dual ℂ D.leviCartan) (H : D.ambientCartan) :
    D.shiftedCompactWeight l H = l (D.identify.symm H) + determinantDifferential
      Q.noncompactNilradical ((H : R.kAlgebra) : R.complexLieAlgebra) (D.noncompactBracket H) := by
  obtain ⟨X,rfl⟩ := D.identify.surjective H
  simp only [shiftedCompactWeight,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.add_apply]
  suffices ∀ h, Q.transferTrace X = determinantDifferential Q.noncompactNilradical
      ((D.identify X : R.kAlgebra) : R.complexLieAlgebra) h from congrArg (l X + ·) (this _)
  rw [D.identify_eq]
  intro h
  rfl

theorem shifted_weight_vector {f : μ.module.Space →ₗ[ℂ] τ.module.Space}
    (hf : Q.IsTwistedIntertwiner μ τ f) (l : Module.Dual ℂ D.leviCartan) (x : μ.module.Space)
    (hx : ∀ H : D.leviCartan, μ.module.lieAction H x = l H • x) (H : D.ambientCartan) :
    τ.module.lieAction H (f x) = D.shiftedCompactWeight l H • f x := by
  obtain ⟨X,rfl⟩ := D.identify.surjective H
  have he : (D.identify X : R.kAlgebra) = Q.compactLieInclusion X := Subtype.ext (D.identify_eq X)
  rw [he,hf.lie,hx,map_smul]
  simp only [shiftedCompactWeight,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.add_apply,add_smul]
  rfl

private theorem kill_of_scalar (x : τ.module.Space) (Y H : R.kAlgebra) (a b c : ℂ)
    (ha : 0 < a.re) (h : ⁅H,Y⁆ = a • Y) (hx : τ.module.lieAction H x = b • x)
    (hy : τ.module.lieAction Y x = c • x) : τ.module.lieAction Y x = 0 := by
  have hc := DFunLike.congr_fun (τ.module.lieAction.map_lie H Y) x
  rw [h,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply,
    Module.End.mul_apply,Module.End.mul_apply,hy,hx,map_smul,map_smul,hx,hy,
    smul_comm c b,sub_self] at hc
  rw [hy]
  exact (smul_eq_zero.mp hc).resolve_left fun e => by simp [e] at ha

theorem isTransfer_of_positive_roots
    (hp : ∀ α : Module.Dual ℂ D.ambientCartan, 0 < (α D.regular).re →
      ∀ Y ∈ cartanWeightSpace D.ambientCartan.toSubmodule α,
        (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical ∨ ∃ Z, Q.compactLieInclusion Z = Y)
    {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hf : Q.IsTwistedIntertwiner μ τ f) (hn : f ≠ 0)
    (hu : ∀ Y : R.kAlgebra, (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, τ.module.lieAction Y (f x) = 0) : D.IsTransfer μ τ := by
  obtain ⟨l,hl⟩ := D.exists_leviHighestWeight μ
  refine ⟨⟨l,D.shiftedCompactWeight l,hl,?_,D.shiftedCompactWeight_eq l⟩,f,hn,fun k x => ?_⟩
  · obtain ⟨x,hx,he,hk⟩ := hl
    have hw := D.shifted_weight_vector hf l x he
    refine ⟨f x,fun h => hx (hf.injective hn (h.trans (map_zero f).symm)),hw,?_⟩
    intro α ha Y hY
    rcases hp α ha Y hY with hy | ⟨Z,rfl⟩
    · exact hu Y hy x
    let β := α.comp D.identify.toLinearMap
    have hb : 0 < (β (D.identify.symm D.regular)).re := by simpa [β] using ha
    have hz : Z ∈ cartanWeightSpace D.leviCartan.toSubmodule β := by
      intro H
      apply Q.compactLieInclusion_injective
      rw [LieHom.map_lie,map_smul]
      have hi : Q.compactLieInclusion H = (D.identify H : R.kAlgebra) :=
        Subtype.ext (D.identify_eq H).symm
      rw [hi]
      exact hY (D.identify H)
    apply kill_of_scalar (τ := τ) _ _ _ _ _ (Q.transferTrace Z) ha (hY D.regular) (hw D.regular)
    rw [hf.lie,hk β hb Z hz,map_zero,zero_add]
  · rw [map_smul]
    exact hf k x

end VoganCompactTransfer
end Langlands.RealReductive
