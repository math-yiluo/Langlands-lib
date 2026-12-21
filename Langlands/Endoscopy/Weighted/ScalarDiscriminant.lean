import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.ScalarUnits
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Discriminants in the Lie algebra of an extended ambient group -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LeviExtension
open GroupScheme GroupScheme.GaloisPointComparison
open scoped RationalLie GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  {G' M' : GroupScheme (Spec (CommRingCat.of K))}
  {i : M ⟶ G} {j : M' ⟶ G'} (E : LeviExtension i j)
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom G'.X.hom]

private local instance : IsAffineHom (baseChanged F K G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K)))

private local instance : LocallyOfFiniteType (baseChanged F K G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F K)))

/-- Lie coordinates of the upper ambient group on the original group
with upper coefficients. -/
def lieCoordinates : RationalLie.Space G' ≃ₗ⁅K⁆ Additive (lieKernel G K) :=
  let f : RationalLie.Space G' ≃ₗ⁅K⁆ RationalLie.Space (baseChanged F K G) :=
    { Lie.targetEquiv E.ambient.symm K with
      map_lie' := fun {x y} => Lie.targetMapLinear_lie E.ambient.inv x y }
  f.trans (Lie.kernelBaseChangeLieEquiv F K G)

theorem lieCoordinates_lie (x : RationalLie.Space G) :
    E.lieCoordinates (E.lie x) = lieKernelMapLinear G (Algebra.ofId F K) x := by
  let y := Additive.ofMul (Lie.kernelFieldExtension (K := K) G x.toMul)
  change Lie.kernelBaseChangeLinearEquiv F K G K
    ((Lie.targetEquiv E.ambient K).symm (Lie.targetEquiv E.ambient K y)) = _
  rw [LinearEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  change Lie.kernelBaseChangeEquiv F K G K
    ((Lie.kernelBaseChangeEquiv F K G K).symm _) = _
  exact MulEquiv.apply_symm_apply _ _

theorem discriminant (x : RationalLie.Space G) :
    lieDiscriminant K (E.lie x) = algebraMap F K (lieDiscriminant F x) := by
  rw [← LeviDiscriminant.lieDiscriminant_lieEquiv E.lieCoordinates, E.lieCoordinates_lie]
  exact GeometricLie.discriminant_extend G K x

variable [LocallyOfFiniteType G'.X.hom]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Conjugate upper representatives have the original discriminant order
when extension preserves orders on the base field. -/
theorem discriminant_order (h : ∀ a : F, FML.ord K (algebraMap F K a) = FML.ord F a)
    (x : RationalLie.Space G) (z : RationalLie.Space G') (r : rationalPoints G')
    (hz : z = r • E.lie x) :
    FML.ord K (lieDiscriminant K z) = FML.ord F (lieDiscriminant F x) := by
  rw [hz, LeviDescentActual.lieDiscriminant_smul_rational, E.discriminant, h]

end Langlands.Endoscopy.Weighted.LeviExtension
