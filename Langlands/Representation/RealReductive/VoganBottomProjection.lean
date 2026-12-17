import Langlands.Representation.RealReductive.VoganBottomTest

/-! # The equivariant projection onto the twisted Levi type -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open VoganLieResolution RealReductiveGroup
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R} {z : ℂ}
local notation "Z" => γ.compactGradingPoint
local notation "L" => Q.levi.group

theorem HasRootGeometry.fixes_grading (h : Q.HasRootGeometry γ.cartan γ.weight)
    (k : (L).maximalCompact) : R.compactPair.ad (Q.levi.compactInclusion k) (Z) = Z := by
  obtain ⟨Y,hy⟩ := h.compactLift (lie_self (Z))
  obtain ⟨y,rfl⟩ := imaginary_of_inclusion (X := γ.gradingGenerator) hy
  have hi := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  have he := Q.levi.complexAdjoint_inclusion k.val (Complex.I ⊗ₜ[ℝ] y.val)
  rw [RealReductiveGroup.complexAdjoint_tmul,innerTypeLieCenter A _ (L) hi _ _ (h.lift_central hy)] at he
  rw [← hy]
  exact Subtype.ext he

namespace BottomTest
variable (D : BottomTest γ Q μ τ z)

/-- Projection along the lower spectrum followed by inverse transport
through the twisted embedding. -/
def projection : τ.module.Space →ₗ[ℂ] μ.module.Space :=
  (LinearEquiv.ofInjective D.f (D.twisted.injective D.nonzero)).symm.toLinearMap.comp
    (Submodule.projectionOnto _ _ D.isCompl)

theorem projection_f (x : μ.module.Space) : D.projection (D.f x) = x := by
  unfold projection
  rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_of_mem_left D.isCompl ⟨x,rfl⟩]
  exact (LinearEquiv.ofInjective D.f (D.twisted.injective D.nonzero)).symm_apply_apply x

theorem projection_lower {x : τ.module.Space}
    (hx : x ∈ lowerSpectrum (τ.module.lieAction (Z)) z.re) : D.projection x = 0 := by
  unfold projection
  rw [LinearMap.comp_apply,(Submodule.projectionOnto_apply_eq_zero_iff D.isCompl).mpr hx,map_zero]

theorem projection_equivariant (h : Q.HasRootGeometry γ.cartan γ.weight)
    (k : (L).maximalCompact) (v : τ.module.Space) :
    D.projection (τ.module.groupAction (Q.levi.compactInclusion k) v) =
      Q.transferDeterminant k • μ.module.groupAction k (D.projection v) := by
  obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (D.spans.ge (show v ∈ (⊤ : Submodule ℂ τ.module.Space) from trivial))
  have hl := τ.lowerSpectrum_inv (Z) (Q.levi.compactInclusion k⁻¹) z.re y (by
    rw [h.fixes_grading]; exact hy)
  rw [map_inv Q.levi.compactInclusion,inv_inv] at hl
  rw [map_add,← D.twisted k x,map_add,map_smul,D.projection_f,D.projection_lower hl,
    map_add,D.projection_f,D.projection_lower hy,add_zero,add_zero]

end BottomTest
end Langlands.RealReductive.VoganThetaParabolic
