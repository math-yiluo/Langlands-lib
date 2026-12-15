import Langlands.Representation.RealReductive.VoganRootGeometry
import Langlands.Representation.RealReductive.CartanRootRegularity

/-! # The split centralizer in the theta-stable Levi -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "L" => γ.thetaParabolic.levi.group

/-- The grading generator in the real Cartan. -/
def compactPoint : γ.cartan.lie :=
  ⟨γ.cartan.compactDual γ.weight, (γ.cartan.compactDual γ.weight).2.1⟩

private theorem splitDual_eq_zero {α : W} (h : γ.cartan.IsImaginaryRoot α) :
    γ.cartan.splitDual α = 0 := by
  let X := γ.cartan.splitDual α
  apply Subtype.ext
  by_contra hn
  have hp := R.lieAlgebraTraceForm_daggerLie_pos hn
  have hd : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp X.2.2)
  change 0 < R.lieAlgebraTraceForm X (R.daggerLie X) at hp
  rw [hd, show R.lieAlgebraTraceForm X X = _ from γ.cartan.trace_splitDual α X,
    h.2 X, Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem rootDegree_ne_zero_of_imaginary {α : W} (h : γ.cartan.IsImaginaryRoot α) :
    γ.rootDegree α ≠ 0 := by
  intro hz
  obtain ⟨X,hX,h0⟩ := (γ.zeroCoroot_iff h.1).mpr hz
  have he : γ.cartan.compactProjection X = X := by
    obtain ⟨c,_,rfl⟩ := h.1.coroot_pos_smul hX
    rw [map_smul, VoganCartan.rootDual, map_add, γ.cartan.compactProjection_of_split,
      map_smul, γ.cartan.compactProjection_of_compact]
    have hs : γ.cartan.ofReal ⟨γ.cartan.splitDual α,(γ.cartan.splitDual α).2.1⟩ = 0 := by
      apply Subtype.ext
      simp [VoganCartan.ofReal, γ.splitDual_eq_zero h]
    rw [hs]
  rw [VoganCartan.compactWeight, LinearMap.comp_apply, he] at h0
  exact (γ.regular α h).2 X hX |>.2 (by rw [h0]; rfl)

theorem exists_regular_translate : ∃ H : γ.cartan.lie, (H : R.lieAlgebra) ∈ R.pSpace ∧
    R.IsRegularElement γ.cartan.lie (γ.compactPoint + H) := by
  obtain ⟨H,hH,hreg⟩ := exists_cartan_splitRegular γ.cartan.thetaStable
  refine ⟨H,hH,?_⟩
  intro β hβ h0
  obtain ⟨α,rfl⟩ := γ.cartan.restrictWeight_bijective.2 β
  have ha := (γ.cartan.isRoot_iff α).mpr hβ
  rw [map_add] at h0
  have hk : (γ.cartan.restrictWeight α γ.compactPoint).re = 0 :=
    ha.re_eq_zero (γ.cartan.compactDual γ.weight)
  have hs : (γ.cartan.restrictWeight α H).im = 0 := ha.im_eq_zero ⟨H,H.2,hH⟩
  have hreal := congrArg Complex.re h0
  rw [Complex.add_re, hk, zero_add, Complex.zero_re] at hreal
  have him : R.IsImaginaryCartanRoot γ.cartan.lie (γ.cartan.restrictWeight α) :=
    Classical.byContradiction fun hn => hreg _ hβ hn hreal
  have hi : γ.cartan.IsImaginaryRoot α := by
    refine ⟨ha, fun X => Complex.ext (him.2 ⟨X,X.2.1⟩) (ha.im_eq_zero X)⟩
  have hzero := congrArg Complex.im h0
  rw [Complex.add_im, hs, add_zero, Complex.zero_im] at hzero
  exact γ.rootDegree_ne_zero_of_imaginary hi (neg_eq_zero.mpr hzero)

theorem levi_commute_generator (X : (L).lieAlgebra) :
    Commute (X : A) ((γ.compactPoint : R.lieAlgebra) : A) := by
  have hm : γ.thetaParabolic.levi.complexInclusion ((1 : ℂ) ⊗ₜ[ℝ] X) ∈
      LinearMap.range γ.thetaParabolic.levi.complexInclusion.toLinearMap := ⟨_,rfl⟩
  have hr : LinearMap.range γ.thetaParabolic.levi.complexInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra
        (Complex.I ⊗ₜ[ℝ] (γ.gradingGenerator : R.lieAlgebra))) :=
    R.thetaParabolicOfGrading_levi γ.gradingGenerator
      (connectedRealPointsInnerType A G R γ.connectedRealPoints) γ.grading_span
  rw [hr, LinearMap.mem_ker, LieAlgebra.ad_apply,
    RealReductiveSubgroup.complexInclusion_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    mul_one] at hm
  have he : ⁅(γ.compactPoint : R.lieAlgebra),γ.thetaParabolic.levi.lieInclusion X⁆ = 0 := by
    simpa [compactPoint, gradingGenerator] using
      congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hm
  exact (show Commute ((γ.compactPoint : R.lieAlgebra) : A) (X : A) from
    sub_eq_zero.mp (congrArg (fun Y : R.lieAlgebra => (Y : A)) he)).symm

theorem mem_cartan_of_commute_split (X : (L).lieAlgebra)
    (h : ∀ H ∈ γ.cartan.ambientSplitLie, Commute (X : A) H) :
    γ.thetaParabolic.levi.lieInclusion X ∈ γ.cartan.lie := by
  obtain ⟨H,hH,hreg⟩ := γ.exists_regular_translate
  have hc := h (H : R.lieAlgebra) (Submodule.mem_map_of_mem
    (show (H : R.lieAlgebra) ∈ γ.cartan.splitLie from ⟨H.2,hH⟩))
  have hcomm := ((γ.levi_commute_generator X).add_right hc).symm
  change γ.thetaParabolic.levi.lieInclusion X ∈ γ.cartan.lie.toSubmodule
  rw [← R.ker_ad_eq_of_isRegularElement γ.cartan.thetaStable.1 hreg, LinearMap.mem_ker,
    LieAlgebra.ad_apply]
  exact Subtype.ext (sub_eq_zero.mpr hcomm.eq)

theorem split_maximal (X : (L).lieAlgebra) (hp : X ∈ (L).pSpace)
    (h : ∀ H ∈ γ.cartan.ambientSplitLie, Commute (X : A) H) :
    (X : A) ∈ γ.cartan.ambientSplitLie := by
  have he := (L).mem_pSpace.mp hp
  rw [γ.thetaParabolic.levi.dagger_eq] at he
  exact ⟨γ.thetaParabolic.levi.lieInclusion X, ⟨γ.mem_cartan_of_commute_split X h,
    R.mem_pSpace.mpr he⟩, rfl⟩

theorem zeroLevi_abelian (P : ParabolicPair (L)) (hp : P.splitPart = γ.cartan.ambientSplitLie) :
    IsLieAbelian P.zeroLeviLieAlgebra := by
  have hm (X : P.zeroLeviLieAlgebra) : γ.thetaParabolic.levi.lieInclusion X ∈ γ.cartan.lie := by
    apply γ.mem_cartan_of_commute_split
    rw [← hp]
    exact fun H hH => (X.2 H hH).1
  constructor
  intro X Y
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mpr (γ.cartan.commute _ (hm X) _ (hm Y)).eq))

end Langlands.RealReductive.VoganCharacterData
