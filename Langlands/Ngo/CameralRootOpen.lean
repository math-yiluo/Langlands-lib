import Langlands.Ngo.CameralFixed
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof

/-! # The open subgroup of the fixed Weil model -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y} (M : FixedModel k P)

/-- An open affine subgroup representing the prescribed root conditions,
including its embedding in the given fixed group. -/
structure RootModel where
  group : CommGroupScheme (Spec (CommRingCat.of (toralInvariants k P)))
  incl : group.toGrp ⟶ M.group.toGrp
  pointsIso : affinePointFunctor group.toGrp ≅ rootFunctor k P
  affine : IsAffine group.toGrp.X.left
  immersion : IsOpenImmersion incl.hom.hom.left
  incl_app : ∀ (A : Test k P) (x : affinePoints group.toGrp A),
    M.pointsIso.hom.app A (affinePointsTarget group.toGrp incl A x) =
      (inclusion k P).app A (pointsIso.hom.app A x)

variable {M}

theorem RootModel.smooth (N : RootModel M) : Smooth N.group.toGrp.X.hom := by
  have := M.smooth
  have := N.immersion
  rw [← Over.w N.incl.hom.hom]
  infer_instance

/-- The identity component of the open subgroup is also the relative
identity component of the ambient fixed group. -/
theorem RootModel.neutral (N : RootModel M) :
    ∃ (C : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))) (i : C ⟶ N.group.toGrp),
      IsRelativeIdentityComponent N.group.toGrp i ∧
      IsRelativeIdentityComponent M.group.toGrp (i ≫ N.incl) := by
  have := M.smooth
  have := N.immersion
  obtain ⟨C, i, hi, _⟩ := RelativeIdentityComponent.smoothStructure.1 _ _ N.smooth
  exact ⟨C, i, hi, RelativeIdentityComponent.comp_open N.incl i hi⟩

theorem RootModel.contains_neutral (N : RootModel M)
    {C : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))} {i : C ⟶ M.group.toGrp}
    (hi : IsRelativeIdentityComponent M.group.toGrp i) :
    ∃ j : C ⟶ N.group.toGrp, j ≫ N.incl = i := by
  obtain ⟨D, j, _, hj⟩ := N.neutral
  exact ⟨(hi.iso hj).hom ≫ j, by rw [Category.assoc, hi.iso_hom_comp hj]⟩

end Cameral

/-- On the split quotient the reflection condition is represented by an
affine open subgroup of every fixed model. -/
def CameralRootOpenStatement : Prop :=
  ∀ (k : Type u) [Field k] (I : Type v) [Finite I] (X : Type u) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ M : Cameral.FixedModel k P, Nonempty (Cameral.RootModel M)

end Langlands.Ngo
