import Langlands.Representation.RealReductive.VoganHighestGraph
import Langlands.Representation.RealReductive.VoganMatchingHighest
import Langlands.Representation.RealReductive.CompactLieCompleteReducibility
import Langlands.Representation.RealReductive.InvariantRealGrading

/-! # Invariant complements for the two compact Levi actions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup VoganLieResolution Langlands.Algebra.IsPositiveAdjointForm
open scoped TensorProduct
open private VoganCompactType.differential_eigen_of_pow from
  Langlands.Representation.RealReductive.VoganBottomSpectrum
open private RealGrading.basis_in_span from
  Langlands.Representation.RealReductive.InvariantRealGrading
open private RealReductiveGroup.isSemisimple_of_eigenbasis from
  Langlands.Representation.RealReductive.CompactCartanTensorComplements
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem VoganCompactType.semisimple_differential (τ : VoganCompactType.{u,v,w} R)
    (X : R.realKAlgebra) : (τ.compactDifferential X).IsSemisimple := by
  let := τ.finite
  let D := τ.compactDifferential X
  have he : (⨆ c : ℂ, D.eigenspace c) = ⊤ := by
    refine top_unique ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top D]
    refine iSup_mono fun c x hx => ?_
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace D c x).mp hx
    rw [Module.End.mem_eigenspace_iff]
    exact sub_eq_zero.mp (VoganCompactType.differential_eigen_of_pow τ X c n x hn)
  let s : Set τ.module.Space := ⋃ c : ℂ, ↑(D.eigenspace c)
  obtain ⟨b,hb⟩ := RealGrading.basis_in_span (s := s) (by
    simpa only [s,Submodule.span_iUnion,Submodule.span_eq] using he)
  choose c hc using fun i => Set.mem_iUnion.mp (hb i)
  exact RealReductiveGroup.isSemisimple_of_eigenbasis D b c
    (fun i => Module.End.mem_eigenspace_iff.mp (hc i))

theorem RealReductiveGroup.compact_parts (Z : R.kAlgebra) :
    ∃ X Y : R.realKAlgebra, Z = R.compactTmul 1 X + Complex.I • R.compactTmul 1 Y := by
  let e := R.kAlgebraComplexificationEquiv
  obtain ⟨z,rfl⟩ := e.surjective Z
  refine ⟨reTensor _ z,imTensor _ z,?_⟩
  have h := congrArg e (one_tmul_re_add_I_tmul_im z)
  rw [map_add,show Complex.I ⊗ₜ[ℝ] imTensor _ z =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imTensor _ z) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
    map_smul] at h
  exact h.symm

theorem RealReductiveGroup.splitsInvariant_of_real {E : Type w} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hd : ∀ X, (d (R.compactTmul 1 X)).IsSemisimple) : SplitsInvariant d := by
  apply R.exists_kAlgebra_invariant_complement d
  intro Z hz
  obtain ⟨X,Y,rfl⟩ := compact_parts Z
  let x := R.compactTmul 1 X
  let y := Complex.I • R.compactTmul 1 Y
  have hh : ⁅x,x+y⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hz x
  rw [lie_add,lie_self,zero_add] at hh
  have hc : Commute (d x) (d y) := by
    apply sub_eq_zero.mp
    change ⁅d x,d y⁆ = 0
    rw [← LieHom.map_lie,hh,map_zero]
  rw [map_add]
  exact Module.End.IsSemisimple.add_of_commute hc (hd X) (by
    rw [map_smul]
    exact Module.End.IsSemisimple_smul _ (hd Y))

local notation "C" => R.compactModel

variable (R) in
/-- The full complex Lie algebra of the connected compact model viewed in its compact pair. -/
def RealReductiveGroup.intoModelK :
    (C).complexLieAlgebra →ₗ⁅ℂ⁆ (C).kAlgebra where
  toFun X := ⟨X,by change X ∈ (C).kAlgebra.toSubmodule; rw [compactModel_kAlgebra]; trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R)
local notation "L" => Q.levi.group

/-- Compact Levi inclusion with values in the Lie algebra of the compact model pair. -/
def modelK : (L).kAlgebra →ₗ⁅ℂ⁆ (C).kAlgebra := R.intoModelK.comp Q.modelInclusion

theorem modelK_real (X : (L).realKAlgebra) : ∃ Y : (C).realKAlgebra,
    Q.modelK ((L).compactTmul 1 X) = (C).compactTmul 1 Y := by
  let Y := R.compactModelReal.symm (Q.realCompactInclusion X)
  refine ⟨⟨Y,by rw [R.compactModel_realKAlgebra]; trivial⟩,Subtype.ext ?_⟩
  apply R.compactModelComplex.injective
  change R.compactModelComplex (R.compactModelComplex.symm _) =
    R.compactModelComplex ((1 : ℂ) ⊗ₜ[ℝ] Y)
  rw [LieEquiv.apply_symm_apply,compactModelComplex_tmul,show R.compactModelReal Y = _ from
    R.compactModelReal.apply_symm_apply _]
  rfl

theorem splitsInvariant_model (τ : VoganCompactType.{u,v,w} (C)) :
    SplitsInvariant (τ.module.lieAction.comp Q.modelK) := by
  have := τ.finite
  apply RealReductiveGroup.splitsInvariant_of_real (R := L)
  intro X
  obtain ⟨Y,hY⟩ := Q.modelK_real X
  rw [LieHom.comp_apply,hY]
  exact τ.semisimple_differential Y

theorem splitsInvariant_transfer (μ : VoganCompactType.{u,v,w} (L)) :
    SplitsInvariant (Q.transferLie μ) := by
  have := μ.finite
  have h : SplitsInvariant μ.module.lieAction :=
    RealReductiveGroup.splitsInvariant_of_real (R := L) _ μ.semisimple_differential
  intro U hu
  obtain ⟨T,ht,hT⟩ := h U (fun X v hv => by
    have hv' := hu X v hv
    rw [transferLie_apply] at hv'
    exact (U.add_mem_iff_left (U.smul_mem _ hv)).mp hv')
  refine ⟨T,ht,fun X v hv => ?_⟩
  rw [transferLie_apply]
  exact T.add_mem (hT X v hv) (T.smul_mem _ hv)

end VoganThetaParabolic
end Langlands.RealReductive
