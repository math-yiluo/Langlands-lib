import Langlands.Ngo.DeltaCodimension.ToralDiscScalar
import Langlands.Ngo.Local.CameralNormalization
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.ToralTwistWeyl

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CommRingCat (ofHom)
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo.DeltaCodimension.DiscCover

section Scalar

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable {ι : Type v} {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
    (P : RootDatum ι M M') [Finite P.weylGroup]

variable (k K)

theorem cover_square : IsPullback (Spec.map (ofHom (toralScalarMap k K M)))
    (toralCover K P).left (toralCover k P).left (Spec.map (ofHom (invariantScalarMap k K P))) := by
  apply IsPullback.of_bot _ _ (ToralDisc.base_square k K P)
  · erw [Over.w (toralCover K P), Over.w (toralCover k P)]
    obtain ⟨e, he⟩ := (toralScalarExtension k K M ι M' P (Or.inl inferInstance)).1
    exact ToralDisc.scalar_square (toralScalarMap k K M) e he
  · change Spec.map (ofHom (toralScalarMap k K M)) ≫ Spec.map (ofHom (toralInvariants k P).val.toRingHom) =
      Spec.map (ofHom (toralInvariants K P).val.toRingHom) ≫ Spec.map (ofHom (invariantScalarMap k K P))
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl

end Scalar

variable {k K : Type u} [Field k] [Field K] {ι : Type v} {M : Type u} {M' : Type z}
  [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

abbrev discProjection := Spec.map (ofHom (algebraMap (PowerSeries K) (Local.cameralAlgebra a)))

abbrev discMap := Spec.map (ofHom a.toRingHom)

def discLift : Spec (.of (Local.cameralAlgebra a)) ⟶ (toralSpace K M).left :=
  letI := a.toRingHom.toAlgebra
  Spec.map (ofHom (Algebra.TensorProduct.includeRight (R := toralInvariants K P)
    (A := PowerSeries K) (B := toralAlgebra K M)).toRingHom)

theorem disc_square : IsPullback (discLift a) (discProjection a) (toralCover K P).left (discMap a) := by
  let := a.toRingHom.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (toralInvariants K P) (PowerSeries K) (toralAlgebra K M)).flip

variable (k) [Algebra k K]

abbrev splitLift := discLift a ≫ Spec.map (ofHom (toralScalarMap k K M))

theorem split_square [Finite P.weylGroup] :
    IsPullback (splitLift k a) (discProjection a) (toralCover k P).left
      (discMap a ≫ Spec.map (ofHom (invariantScalarMap k K P))) :=
  (disc_square a).paste_horiz (cover_square k K P)

theorem split_equivariant (w : P.weylGroup) :
    Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ splitLift k a =
      splitLift k a ≫ (toralSpaceTransport k P w.val).asIso.hom.left := by
  let := a.toRingHom.toAlgebra
  let m := (Algebra.TensorProduct.includeRight (R := toralInvariants K P)
    (A := PowerSeries K) (B := toralAlgebra K M)).toRingHom
  let g := ofHom (toralScalarMap k K M) ≫ ofHom m
  have h : g ≫ ofHom (Local.cameralAction a w⁻¹).toRingHom =
      ofHom (toralAction k P w⁻¹).toRingHom ≫ g := by
    ext f
    exact congrArg (Local.cameralFunction a) (toralScalarMap_action k K P w⁻¹ f).symm
  change Spec.map (ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫
      Spec.map (ofHom m) ≫ Spec.map (ofHom (toralScalarMap k K M)) =
    (Spec.map (ofHom m) ≫ Spec.map (ofHom (toralScalarMap k K M))) ≫
      Spec.map (ofHom (toralAction k P w⁻¹).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, h]

end Langlands.Ngo.DeltaCodimension.DiscCover
