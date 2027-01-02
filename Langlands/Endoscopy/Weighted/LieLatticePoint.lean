import Langlands.Endoscopy.Weighted.CompletedLoopExtension
import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Lie lattice membership as extension of a scheme point -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open ValuativeRel
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CompletedLoops
open scoped RationalLie
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (M : IntegralModel R F G)

/-- The generic Lie point in the integral model's vector scheme. -/
def liePoint (x : RationalLie.Space G) : RingPoint R (Lie.vectorScheme M.group) F :=
  Lie.vectorPoints M.group F (M.genericLieEquiv.symm ((GenericLie.equiv R G).symm x))

/-- The generic group point acting on the integral model's vector scheme. -/
def groupPoint (g : rationalPoints G) : Lie.AffinePoints M.group F :=
  Lie.affineBaseChangeEquiv R F M.group F
    (AffineWeil.sectionsCoeffEquiv F G g ≫ M.genericIso.inv.hom.hom)

omit [IsAffineHom G.X.hom] in
theorem groupPoint_left (g : rationalPoints G) :
    (groupPoint M g).left = g.left ≫ intoModel M.genericIso.symm := by
  rw [groupPoint, Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc]
  rfl

theorem liePoint_smul (g : rationalPoints G) (x : RationalLie.Space G) :
    liePoint M (g • x) =
      (Lie.vectorActions M.group).adjointAction.act (groupPoint M g) (liePoint M x) := by
  rw [liePoint, liePoint, (Lie.vectorActions M.group).adjoint_spec]
  apply congrArg (Lie.vectorPoints M.group F)
  let h := AffineWeil.sectionsCoeffEquiv F G g
  change Lie.kernelBaseChangeLinearEquiv R F M.group F
    (Lie.targetMapLinear M.genericIso.inv F (G.adjoint F h x)) = _
  rw [lieKernelHomLinear_adjoint, Lie.kernelBaseChangeLinearEquiv_adjoint]
  rfl

theorem liePoint_extends (x : RationalLie.Space G) :
    Extends R (liePoint M x).left ↔ (GenericLie.equiv R G).symm x ∈ M.lieLattice := by
  rw [extends_iff R (liePoint M x), M.mem_lieLattice]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (Lie.vectorPoints M.group R).surjective y
    refine ⟨z, ?_⟩
    apply M.genericLieEquiv.symm.injective
    rw [M.lieMap_apply, LinearEquiv.symm_apply_apply]
    apply (Lie.vectorPoints M.group F).injective
    refine Eq.trans (Lie.vectorPoints_naturality M.group (Algebra.ofId R F) z) ?_
    exact hy
  · rintro ⟨z, hz⟩
    refine ⟨Lie.vectorPoints M.group R z, ?_⟩
    rw [liePoint, ← hz, M.lieMap_apply, LinearEquiv.symm_apply_apply]
    exact (Lie.vectorPoints_naturality M.group (Algebra.ofId R F) z).symm

section
variable [ValuativeRel F] (N : IntegralModel ↥𝒪[F] F G)

theorem lattice_iff_extends (x : RationalLie.Space G) :
    x ∈ RationalLie.lattice N ↔ Extends ↥𝒪[F] (liePoint N x).left :=
  (liePoint_extends N x).symm

end
end Langlands.Endoscopy.Weighted.CompletedLoops
