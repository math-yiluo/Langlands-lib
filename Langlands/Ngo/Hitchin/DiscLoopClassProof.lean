import Langlands.Ngo.Hitchin.DiscLoopClass
import Langlands.Ngo.Hitchin.DiscCartierPatch

/-! # The class homomorphism for the formal disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace NeutralKernel.Support.Disc

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  (J : CommGroupScheme X.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]

private theorem effective (x : d.loops J) :
    ∃ P : FppfTorsor J.toGrp, IsModification d.toComplement d.toDisc (d.loopPoint J x) P := by
  have := cartierPatchingStatement J.toGrp _ _ _ d.cartier
  exact Modification.exists_modification _ _ _

private def component (x : d.loops J) : picardComponents X J :=
  picardClass X J (d.effective J x).choose

private theorem component_eq (x : d.loops J) (P : FppfTorsor J.toGrp)
    (h : IsModification d.toComplement d.toDisc (d.loopPoint J x) P) :
    d.component J x = picardClass X J P := by
  have := cartierPatchingStatement J.toGrp _ _ _ d.cartier
  obtain ⟨s, t, he⟩ := (d.effective J x).choose_spec
  obtain ⟨s', t', he'⟩ := h
  obtain ⟨f, -⟩ := (Modification.unique_hom _ _ _ _ P s t s' t' he he').exists
  exact picardClass_hom X J f

private theorem component_mul (x y : d.loops J) :
    d.component J (x * y) = d.component J x + d.component J y := by
  obtain ⟨P, hP⟩ := d.effective J x
  obtain ⟨R, hR⟩ := d.effective J y
  let M := picardProduct X J P R
  rw [d.component_eq J x P hP, d.component_eq J y R hR, ← picardClass_product X J M]
  apply d.component_eq
  obtain ⟨s, t, he⟩ := hP
  obtain ⟨s', t', he'⟩ := hR
  refine ⟨lift s s' ≫ M.q, lift t t' ≫ M.q, ?_⟩
  rw [comp_lift_assoc, comp_lift_assoc, he, he', M.smul_left, M.smul_right, map_mul, mul_smul]

private def classHom : d.loops J →* Multiplicative (picardComponents X J) where
  toFun x := ofAdd (d.component J x)
  map_one' := by
    have h := d.component_mul J 1 1
    rw [one_mul] at h
    exact congrArg ofAdd (add_left_cancel ((add_zero _).trans h)).symm
  map_mul' x y := congrArg ofAdd (d.component_mul J x y)

local notation "A" => CommAlgCat.of (CommRingCat.of k) k

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  [Smooth J.X.hom] [IsAffineHom J.X.hom] in
private theorem loopPoint_section_any (a : rationalPoints (d.model J)) :
    d.loopPoint J (sectionLoop (d.model J) a) =
      d.toDisc ≫ baseChangeBasePointsEquiv d.p J.toGrp a := by
  apply Over.OverMorphism.ext
  change ((puncture A ≫ (discOverId (K := k)).hom ≫ a).left ≫ pullback.fst J.X.hom d.p) =
    (puncturedSpec A).hom ≫ (baseChangeBasePointsEquiv d.p J.toGrp a).left
  rw [Over.comp_left, Over.comp_left, baseChangeBasePointsEquiv_left]
  change ((puncture A).left ≫ 𝟙 _ ≫ a.left) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  exact congrArg (· ≫ a.left ≫ pullback.fst J.X.hom d.p)
    (show (puncture A).left = (puncturedSpec A).hom by
      have he := Over.w (puncture A ≫ (discOverId (K := k)).hom)
      change ((puncture A).left ≫ 𝟙 _) ≫ 𝟙 _ = _ at he
      simpa only [Category.comp_id] using he)

private theorem integral_class (a : rationalPoints (d.model J)) :
    d.classHom J (sectionLoop (d.model J) a) = 1 := by
  obtain ⟨P, hP⟩ := d.effective J 1
  rw [← map_one (d.classHom J)]
  apply congrArg ofAdd
  rw [d.component_eq J 1 P hP]
  apply d.component_eq
  have he := hP.changeFrame (baseChangeBasePointsEquiv d.p J.toGrp a)
  rw [map_one, mul_one] at he
  rwa [d.loopPoint_section_any]

private theorem natural_class {H : CommGroupScheme X.left} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (i : J ⟶ H) (x : d.loops J) :
    (d.classHom H (targetLoop ((GroupScheme.baseChange d.p).map (CommGroupScheme.groupHom i)) x)).toAdd =
      picardComponentsMap X i (d.classHom J x).toAdd := by
  let φ := CommGroupScheme.groupHom i
  obtain ⟨P, hP⟩ := d.effective J x
  obtain ⟨Q, ⟨α⟩⟩ := Along.exists_extension twistedTorsorStatement φ P
  change d.component H _ = picardComponentsMap X i (d.component J x)
  rw [d.component_eq J x P hP, picardComponentsMap_class X i α]
  apply d.component_eq
  obtain ⟨s, t, he⟩ := hP
  refine ⟨s ≫ α.hom, t ≫ α.hom, ?_⟩
  have hn : d.loopPoint H (targetLoop ((GroupScheme.baseChange d.p).map φ) x) =
      d.loopPoint J x ≫ φ.hom.hom :=
    Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj d.p) x φ.hom.hom
  rw [← Category.assoc, he, α.equivariant, Category.assoc, hn]

end NeutralKernel.Support.Disc

/-- The component of the modification is independent of the gluing choice. -/
theorem discLoopClass : DiscLoopClassStatement.{u} := by
  intro k _ X _ _ _ K D v d
  exact ⟨⟨fun J _ _ => d.classHom J, fun J _ _ => d.effective J,
    fun J _ _ => d.component_eq J, fun J _ _ => d.integral_class J,
    fun {J H} _ _ _ _ => d.natural_class J⟩⟩

end Langlands.Ngo.Hitchin
