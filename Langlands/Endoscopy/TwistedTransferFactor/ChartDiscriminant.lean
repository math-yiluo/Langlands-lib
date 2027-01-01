import Langlands.Endoscopy.TwistedTransferFactor.TorusDeterminant
import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # The geometric source determinant in norm coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ) (t : rationalPoints N.P.torus.toGrp)

/-- The KS determinant of the twisted action minus the identity modulo
all directions of the pinned maximal torus. -/
def chartQuotientDet [LocallyOfFiniteType G.X.hom] : K :=
  LinearMap.det (TorusDeterminant.displacement (adjointDifferential α (N.sourceT t * N.e))
    (Lie.targetMapLinear (CommGroupScheme.groupHom N.a.torusIso.hom) K)
    (Lie.targetMapLinear N.P.inclusion K) (by
      intro x
      unfold adjointDifferential
      rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, N.torus_square,
        Lie.targetMapLinear_comp, LinearMap.comp_apply]))

/-- The same quotient determinant with the sign of `movingDet`. -/
def signedChartDet [LocallyOfFiniteType G.X.hom] : K :=
  let n := Module.finrank K (Additive (lieKernel G K) ⧸
    LinearMap.range (Lie.targetMapLinear N.P.inclusion K))
  (-1 : K) ^ n * chartQuotientDet N t

/-- The pinned torus is the centralizer of the neutral fixed subgroup, and
its moving determinant accounts for the difference of quotient conventions. -/
def ChartDiscriminantStatement : Prop :=
  ∀ {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ) (t : rationalPoints N.P.torus.toGrp)
    (m : RegularModel α (N.sourceT t * N.e)),
    let A : CommGroupScheme (Spec (CommRingCat.of K)) :=
      { toGrp := identityComponent m.Z, comm := m.torus.isCommMonObj }
    torusCentralizer (T := A) (identityComponentι m.Z ≫ m.i) = SubgroupFunctor.range N.P.inclusion ∧
    movingDet (adjointDifferential α (N.sourceT t * N.e)) = N.twistDet * signedChartDet N t

end Langlands.Endoscopy.TwistedTransferFactor
