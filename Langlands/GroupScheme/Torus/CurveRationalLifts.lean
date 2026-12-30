import Langlands.FieldTheory.QuasiAlgClosedDimension
import Langlands.GroupScheme.Rational.DimensionLEOneTorusCocycleVanishingProof
import Langlands.GroupScheme.Torus.QuotientRationalSurjectivityProof
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.GroupScheme.FppfTorsor
import Langlands.AlgebraicGeometry.SmoothFiniteGaloisPoint
import WeilConjectures.AlgebraicGeometry.Curve.Brauer
import WeilConjectures.Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # Generic sections and generic lifts for tori over curves -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A torsor under a torus over a C₁ field has a rational section. -/
theorem FppfTorsor.exists_section_of_quasiAlgClosed {F : Type u} [Field F]
    [IsQuasiAlgClosed F] {T : GroupScheme (Spec (.of F))} (hT : IsTorus T)
    (P : FppfTorsor T) : ∃ s : Spec (.of F) ⟶ P.X.left, s ≫ P.X.hom = 𝟙 _ := by
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T hT
  have : IsAffineHom T.X.hom := isAffineHom_of_isAffine _
  have := hT.smooth
  have := P.affine
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul T P.X
    P.flat P.surjective inferInstance P.isIso_leftSMul
  obtain ⟨x, _⟩ := P.X.hom.surjective (IsLocalRing.closedPoint F)
  have : Nonempty P.X.left := ⟨x⟩
  obtain ⟨L, hL, ha, hfin, hgal, t, ht⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteGalois_point_of_smooth F P.X.hom
  let U := GaloisCocycle.cover F L
  let u : U ⟶ P.X := Over.homMk t ht
  have : EffectiveEpi U.hom := by
    obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc F L
    change EffectiveEpi (Spec.map (CommRingCat.ofHom (algebraMap F L)))
    infer_instance
  exact exists_section_of_isTrivial P.isIso_leftSMul u
    (hT.cocycle_isTrivial_of_dimensionLEOne F L T
      (FieldTheory.hasDimensionLEOne_of_quasiAlgClosed F) _)

/-- On a field test over a C₁ field of definition for the fibre, lift a point
through a surjective homomorphism with toric source, target and kernel. -/
theorem lift_point_of_quasiAlgClosed {S : Scheme.{u}} {A B : GroupScheme S}
    (q : A ⟶ B) (hq : Surjective q.hom.hom.left) {F : Type u} [Field F]
    [IsQuasiAlgClosed F] (b : Spec (.of F) ⟶ S)
    (hA : IsTorus ((baseChange b).obj A)) (hB : IsTorus ((baseChange b).obj B))
    (hK : IsTorus ((baseChange b).obj (kernel q))) (y : Over.mk b ⟶ B.X) :
    ∃ x : Over.mk b ⟶ A.X, x ≫ q.hom.hom = y := by
  have hs : Surjective ((baseChange b).map q).hom.hom.left :=
    MorphismProperty.of_isPullback (baseChange_map_isPullback b q).flip hq
  have hk := IsTorus.of_iso (kernelBaseChangeIso b q).symm hK
  have hc := dimensionLEOneTorusCocycleVanishing F
    (FieldTheory.hasDimensionLEOne_of_quasiAlgClosed F)
  obtain ⟨x, hx⟩ := torusQuotientRationalSurjectivity F hc _ _ hA hB _ hs hk
    ((baseChangeBasePointsEquiv b B).symm y)
  refine ⟨baseChangeBasePointsEquiv b A x, ?_⟩
  rw [← baseChangeBasePointsEquiv_comp]
  exact (congrArg (baseChangeBasePointsEquiv b B) hx).trans
    ((baseChangeBasePointsEquiv b B).apply_symm_apply _)

section Curve
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve f] [IsIntegral C]

include f in
/-- A generically toric group on an integral curve over an algebraically closed
field has Zariski generically trivial torsors. -/
theorem FppfTorsor.exists_section_on_open {B : GroupScheme C}
    (hB : IsTorus ((baseChange C.fromSpecFunctionField).obj B)) (R : FppfTorsor B) :
    ∃ U : C.Opens, (U : Set C).Nonempty ∧ Nonempty (Over.mk U.ι ⟶ R.X) := by
  have := IsCurve.isQuasiAlgClosed_functionField f
  let generic := C.fromSpecFunctionField
  obtain ⟨t, ht⟩ := FppfTorsor.exists_section_of_quasiAlgClosed hB (R.pullback generic)
  have he : (t ≫ pullback.fst R.X.hom generic) ≫ R.X.hom = generic ≫ 𝟙 C := by
    change t ≫ pullback.snd R.X.hom generic = 𝟙 _ at ht
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp, Category.comp_id]
  let p := Scheme.PartialMap.ofFromSpecStalk (x := genericPoint C) (𝟙 C) R.X.hom _ he
  refine ⟨p.domain, ⟨_, Scheme.PartialMap.mem_domain_ofFromSpecStalk (x := genericPoint C) _ _ _ he⟩,
    ⟨Over.homMk p.hom ?_⟩⟩
  exact (Scheme.PartialMap.ofFromSpecStalk_comp (x := genericPoint C) _ _ _ he).trans (Category.comp_id _)

include f in
/-- Spread a lift at the generic point of the test curve over a nonempty open.
The point to be lifted is part of the structure map for the partial map. -/
theorem lift_point_on_open {S : Scheme.{u}} {A B : GroupScheme S}
    (q : A ⟶ B) [LocallyOfFiniteType q.hom.hom.left] (hq : Surjective q.hom.hom.left)
    (b : C ⟶ S) (hA : IsTorus ((baseChange (C.fromSpecFunctionField ≫ b)).obj A))
    (hB : IsTorus ((baseChange (C.fromSpecFunctionField ≫ b)).obj B))
    (hK : IsTorus ((baseChange (C.fromSpecFunctionField ≫ b)).obj (kernel q)))
    (y : Over.mk b ⟶ B.X) :
    ∃ (U : C.Opens) (x : Over.mk (U.ι ≫ b) ⟶ A.X), (U : Set C).Nonempty ∧
      x ≫ q.hom.hom = (Over.homMk U.ι rfl : Over.mk (U.ι ≫ b) ⟶ Over.mk b) ≫ y := by
  have := IsCurve.isQuasiAlgClosed_functionField f
  let generic := C.fromSpecFunctionField
  let i : Over.mk (generic ≫ b) ⟶ Over.mk b := Over.homMk generic rfl
  obtain ⟨t, ht⟩ := lift_point_of_quasiAlgClosed q hq (generic ≫ b) hA hB hK (i ≫ y)
  have he : t.left ≫ q.hom.hom.left = generic ≫ y.left := congrArg CommaMorphism.left ht
  let p := Scheme.PartialMap.ofFromSpecStalk (X := C) (x := genericPoint C) y.left q.hom.hom.left _ he
  have hp : p.hom ≫ q.hom.hom.left = p.domain.ι ≫ y.left :=
    Scheme.PartialMap.ofFromSpecStalk_comp (x := genericPoint C) _ _ _ he
  have hw : p.hom ≫ A.X.hom = p.domain.ι ≫ b := by
    rw [← Over.w q.hom.hom, ← Category.assoc, hp, Category.assoc, Over.w y]
    rfl
  exact ⟨p.domain, Over.homMk p.hom hw, ⟨_, Scheme.PartialMap.mem_domain_ofFromSpecStalk (x := genericPoint C) _ _ _ he⟩,
    Over.OverMorphism.ext hp⟩

end Curve
end Langlands.GroupScheme
