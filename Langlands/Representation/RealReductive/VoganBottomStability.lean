import Langlands.Representation.RealReductive.VoganAlignedTop
import Langlands.Representation.RealReductive.VoganBottomLabels
import Langlands.Representation.RealReductive.VoganRootGeometry
import Langlands.Representation.RealReductive.VoganMixedParabolic

/-! # Stability of compact bottom spaces for the character grading -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealGrading VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {γ : VoganCharacterData R}

/-- The imaginary compact direction dual to the compact part of the weight. -/
def VoganCharacterData.compactGradingPoint (γ : VoganCharacterData R) : R.kAlgebra :=
  R.compactTmul Complex.I γ.gradingGenerator

namespace VoganThetaParabolic
local notation "Z" => γ.compactGradingPoint
local notation "T" => (γ.compactGradingPoint : R.complexLieAlgebra)
local notation "j" => Q.levi.complexInclusion

theorem lie_eq_sup_levi_nil (Q : VoganThetaParabolic R) :
    Q.lie.toSubmodule = LinearMap.range Q.levi.complexInclusion.toLinearMap ⊔ Q.ambientNilradical := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,n,he⟩ := Q.exists_levi_add_nil ⟨x,hx⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨y,rfl⟩,_,⟨n.val,n.property,rfl⟩,congrArg Subtype.val he.symm⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨y,rfl⟩; exact Q.leviInLie y
    · rintro _ ⟨y,_,rfl⟩; exact y.property

namespace HasRootGeometry
variable (h : Q.HasRootGeometry γ.cartan γ.weight)
include h

theorem levi_eq_ker : LinearMap.range (j).toLinearMap =
    LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra (T)) := by
  rw [h.2.2.1,← γ.thetaParabolic_hasRootGeometry.2.2.1]
  exact R.thetaParabolicOfGrading_levi γ.gradingGenerator _ γ.grading_span

theorem nil_eq_positive : Q.ambientNilradical = positivePart (T) := by
  rw [h.2.2.2,← γ.thetaParabolic_hasRootGeometry.2.2.2]
  exact R.thetaParabolicOfGrading_nilradical γ.gradingGenerator _ γ.grading_span

theorem lie_eq_nonnegative : Q.lie = nonnegativeLie (T) := by
  suffices Q.lie.toSubmodule = γ.thetaParabolic.lie.toSubmodule from
    SetLike.ext fun x => show x ∈ Q.lie.toSubmodule ↔ x ∈ γ.thetaParabolic.lie.toSubmodule by rw [this]
  rw [Q.lie_eq_sup_levi_nil,γ.thetaParabolic.lie_eq_sup_levi_nil,h.2.2.1,h.2.2.2,
    γ.thetaParabolic_hasRootGeometry.2.2.1,γ.thetaParabolic_hasRootGeometry.2.2.2]

theorem compactLift {Y : R.kAlgebra} (hc : ⁅Z,Y⁆ = 0) :
    ∃ y, Q.compactLieInclusion y = Y := by
  have hm : Y.val ∈ LinearMap.range (j).toLinearMap := by
    rw [h.levi_eq_ker]
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val hc)
  obtain ⟨y,hy⟩ := hm
  change j y = Y.val at hy
  refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
  apply Q.levi.group.mem_kAlgebra_iff_complexLieCartan.mpr
  apply Q.leviInclusion_injective
  rw [← Q.levi.complexLieCartan_inclusion,hy]
  exact R.mem_kAlgebra_iff_complexLieCartan.mp Y.property

theorem stabilizer_lift {k : R.maximalCompact} (hk : R.compactPair.ad k (Z) = Z) :
    ∃ l, Q.levi.compactInclusion l = k := by
  have ha : R.complexAdjoint (k : G) (T) = T := by
    rw [← pairAdjoint_eq_complexAdjoint]
    exact congrArg Subtype.val hk
  have hn : (k : G) ∈ R.complexLieNormalizer Q.lie := by
    rw [h.lie_eq_nonnegative]
    exact map_mem_nonnegativeLie_iff _ _ ha
  exact ⟨⟨⟨_,hn⟩,(Q.levi.mem_maximalCompact _).mpr k.property⟩,rfl⟩

end HasRootGeometry

namespace IsTwistedIntertwiner
variable {μ : VoganCompactType.{u,v,w} Q.levi.group} {τ : VoganCompactType.{u,v,w'} R}
  {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hf : Q.IsTwistedIntertwiner μ τ f)
  (h : Q.HasRootGeometry γ.cartan γ.weight)
include hf h

theorem stable_range (hu : ∀ Y : R.kAlgebra, Y.val ∈ Q.ambientNilradical →
    ∀ x, τ.module.lieAction Y (f x) = 0) (Y : R.kAlgebra) (r : ℝ) (hr : 0 ≤ r)
    (he : ⁅Z,Y⁆ = (r : ℂ) • Y) : ∀ x ∈ LinearMap.range f, τ.module.lieAction Y x ∈ LinearMap.range f := by
  rintro _ ⟨x,rfl⟩
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr,Complex.ofReal_zero,zero_smul] at he
    obtain ⟨y,rfl⟩ := h.compactLift he
    rw [hf.lie]
    exact (LinearMap.range f).add_mem (LinearMap.mem_range_self f _)
      ((LinearMap.range f).smul_mem _ (LinearMap.mem_range_self f _))
  · have hm : Y.val ∈ Q.ambientNilradical := by
      rw [h.nil_eq_positive, positivePart]
      exact Submodule.mem_iSup_of_mem (⟨r,hr⟩ : {a : ℝ // 0 < a})
        (Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val he))
    rw [hu Y hm]
    exact (LinearMap.range f).zero_mem

theorem fixed_range (k : R.maximalCompact) (hk : R.compactPair.ad k (Z) = Z) :
    ∀ x ∈ LinearMap.range f, τ.module.groupAction k⁻¹ x ∈ LinearMap.range f := by
  obtain ⟨l,rfl⟩ := h.stabilizer_lift hk
  rintro _ ⟨x,rfl⟩
  rw [← map_inv,← hf]
  exact (LinearMap.range f).smul_mem _ (LinearMap.mem_range_self f _)

end IsTwistedIntertwiner
end VoganThetaParabolic
end Langlands.RealReductive
