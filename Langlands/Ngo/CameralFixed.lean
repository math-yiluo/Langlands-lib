import Langlands.GroupScheme.FixedWeilProof
import Langlands.Ngo.ToralCoverFreeProof
import Langlands.Ngo.CameralRootCondition

/-! # The smooth fixed Weil group on the split quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v z

namespace Langlands.Ngo.Cameral

variable (k : Type u) [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)

/-- The Weil restriction and its fixed subgroup, with the inclusion
identified on all affine points over the quotient. -/
structure FixedModel where
  weil : CommGroupScheme (Spec (CommRingCat.of (toralInvariants k P)))
  group : CommGroupScheme (Spec (CommRingCat.of (toralInvariants k P)))
  incl : group.toGrp ⟶ weil.toGrp
  weilIso : affinePointFunctor weil.toGrp ≅
    FixedWeil.unrestricted (toralInvariants k P) (toralAlgebra k X) X
  pointsIso : affinePointFunctor group.toGrp ≅ fixed k P
  affineWeil : IsAffine weil.toGrp.X.left
  smoothWeil : Smooth weil.toGrp.X.hom
  affine : IsAffine group.toGrp.X.left
  smooth : Smooth group.toGrp.X.hom
  closed : IsClosedImmersion incl.hom.hom.left
  incl_app : ∀ (A : Test k P) (x : affinePoints group.toGrp A),
    weilIso.hom.app A (affinePointsTarget group.toGrp incl A x) =
      (FixedWeil.inclusion (toralInvariantAction k P) (Local.characterAction P)).app A
        (pointsIso.hom.app A x)

variable {k P} [Finite I] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base}

/-- The finite free toral quotient and the invertible Weyl order give
the smooth commutative group $J^1$ over the whole quotient. -/
def fixedModel (hg : GoodCharacteristic k b) : FixedModel k P := by
  refine Classical.choice ?_
  obtain ⟨hw, hu⟩ := weylOrderUnit k I X Y P b hg
  obtain ⟨d⟩ := toralCoverFree k I X Y P b hg
  have : Module.Free (toralInvariants k P) (toralAlgebra k X) := Module.Free.of_basis d
  have : Module.Finite (toralInvariants k P) (toralAlgebra k X) := Module.Finite.of_basis d
  have hunit : IsUnit (Nat.card P.weylGroup : toralInvariants k P) := by
    simpa only [map_natCast] using hu.map (algebraMap k (toralInvariants k P))
  obtain ⟨U, J, i, e, f, hU, sU, hJ, sJ, hi, h⟩ :=
    FixedWeil.representation (toralInvariantAction k P) (Local.characterAction P) hunit
  exact ⟨⟨U, J, i, e, f, hU, sU, hJ, sJ, hi, h⟩⟩

end Langlands.Ngo.Cameral
