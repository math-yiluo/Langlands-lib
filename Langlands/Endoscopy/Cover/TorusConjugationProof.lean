import Langlands.Endoscopy.Cover.TorusConjugation
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage
import Langlands.GroupScheme.ActionDescent
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Lifting conjugation through the central product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj
open GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

namespace TorusConjugation

section Topology

variable {R : CommRingCat.{u}} (H C : GroupScheme (Spec R))
  [IsAffineHom H.X.hom] [IsAffineHom C.X.hom]
  (A : CommAlgCat.{u} R) [TopologicalSpace A] [IsTopologicalRing A]

/-- The point of a product is the product of the points in the two factors. -/
theorem continuous_pair : Continuous (Y := (H ⊗ C).affinePoints A)
    (fun z : H.affinePoints A × C.affinePoints A =>
    (lift z.1 z.2 : (H ⊗ C).affinePoints A)) := by
  have : IsAffineHom (H.X ⊗ C.X).hom := SecondCenter.isAffineHom_tensor H.X C.X
  have : IsAffine (H ⊗ C).X.left := isAffine_of_isAffineHom (H.X ⊗ C.X).hom
  have hl := H.continuous_affinePointPostcomp (H := H ⊗ C) A (lift (𝟙 H.X) 1)
  have hr := C.continuous_affinePointPostcomp (H := H ⊗ C) A (lift 1 (𝟙 C.X))
  refine ((hl.comp continuous_fst).mul (hr.comp continuous_snd)).congr ?_
  intro z
  change (z.1 ≫ lift (𝟙 H.X) (1 : H.X ⟶ C.X)) * (z.2 ≫ lift (1 : C.X ⟶ H.X) (𝟙 C.X)) =
    lift z.1 z.2
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [MonObj.mul_comp, Category.assoc, lift_fst, lift_snd, Category.comp_id,
      MonObj.comp_one, one_mul, mul_one]

/-- Every algebraic action of affine groups is jointly continuous on coefficient points. -/
theorem continuous_action (a : AutomorphicAction H C) :
    Continuous (Y := C.affinePoints A) (fun z : H.affinePoints A × C.affinePoints A =>
      (a.act z.1 z.2 : C.affinePoints A)) :=
  ((H ⊗ C).continuous_affinePointPostcomp (H := C) A a.hom).comp (continuous_pair H C A)

end Topology

section Descent

variable {S : Scheme.{u}} {G C : GroupScheme S} {Z T U : CommGroupScheme S}
  (p : C ⟶ G) (z : Z.toGrp ⟶ G) (q : Z.toGrp ⊗ C ⟶ G)
  [QuasiCompact q.hom.hom.left] [Flat q.hom.hom.left] [Surjective q.hom.hom.left]

/-- Descend conjugation by the second factor through a central quotient. -/
theorem descend (hk : IsCentral (kernelι q)) :
    ∃ A : AutomorphicAction G C, ∀ {X : _root_.CategoryTheory.Over S}
      (w : X ⟶ (Z.toGrp ⊗ C).X) (c : X ⟶ C.X),
      A.act (w ≫ q.hom.hom) c = (w ≫ snd Z.X C.X) * c * (w ≫ snd Z.X C.X)⁻¹ := by
  let B := AutomorphicAction.conjugation (snd Z.toGrp C)
  have h : B.KernelActsTrivially q := by
    intro X y c
    let w := y ≫ (kernelι q).hom.hom
    have hc := commute_of_mem_center (G := Z.toGrp ⊗ C) (hk X y) (lift (1 : X ⟶ Z.X) c)
    have hs := congrArg (fun u : X ⟶ (Z.toGrp ⊗ C).X => u ≫ snd Z.X C.X) hc.eq
    simp only [MonObj.mul_comp, lift_snd] at hs
    rw [AutomorphicAction.restrict_act,AutomorphicAction.conjugation_act]
    change (w ≫ snd Z.X C.X) * c * (w ≫ snd Z.X C.X)⁻¹ = c
    rw [hs,mul_inv_cancel_right]
  refine ⟨B.quotientAction q h,?_⟩
  intro X w c
  rw [AutomorphicAction.quotientAction_act_lift,AutomorphicAction.conjugation_act]
  rfl

/-- A local lift `(r,y)` acts through `y`. Its central first factor has no
influence on conjugation, and over the torus the second factor lies in its preimage. -/
theorem restrict (hz : IsCentral z) (hq : q.hom.hom = subgroupMultiplication z p)
    (hk : IsCentral (kernelι q)) (j : T.toGrp ⟶ G) (i : U.toGrp ⟶ C) (d : U.toGrp ⟶ T.toGrp)
    (hT : center G ≤ SubgroupFunctor.range j)
    (hsq : IsPullback i.hom.hom d.hom.hom p.hom.hom j.hom.hom) :
    ∃ A : AutomorphicAction T.toGrp C, ∀ {X : _root_.CategoryTheory.Over S},
      (∀ (t : X ⟶ T.X) (c : X ⟶ C.X),
        A.act t c ≫ p.hom.hom = (t ≫ j.hom.hom) * (c ≫ p.hom.hom) * (t ≫ j.hom.hom)⁻¹) ∧
      (∀ (t : X ⟶ T.X) (u : X ⟶ U.X), A.act t (u ≫ i.hom.hom) = u ≫ i.hom.hom) ∧
      (∀ (u : X ⟶ U.X) (c : X ⟶ C.X),
        A.act (u ≫ d.hom.hom) c = (u ≫ i.hom.hom) * c * (u ≫ i.hom.hom)⁻¹) := by
  obtain ⟨B,hB⟩ := descend q hk
  have hm {V : _root_.CategoryTheory.Over S} (w : V ⟶ (Z.toGrp ⊗ C).X) :
      w ≫ q.hom.hom = ((w ≫ fst Z.X C.X) ≫ z.hom.hom) * ((w ≫ snd Z.X C.X) ≫ p.hom.hom) := by
    rw [hq,← comp_subgroupMultiplication,lift_comp_fst_snd]
  refine ⟨B.restrict j,?_⟩
  intro X
  refine ⟨?_,?_,?_⟩
  · intro t c
    rw [AutomorphicAction.restrict_act]
    apply AutomorphicAction.hom_ext_of_local_quotient_lift q (t ≫ j.hom.hom)
    intro V b w hw
    rw [← Category.assoc,B.naturality,MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,hw,hB,
      MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,hm,← Category.assoc b c]
    have hc := commute_of_mem_center (hz V (w ≫ fst Z.X C.X))
      (((w ≫ snd Z.X C.X) ≫ p.hom.hom) * ((b ≫ c) ≫ p.hom.hom) *
        ((w ≫ snd Z.X C.X) ≫ p.hom.hom)⁻¹)
    have hc' := congrArg (fun y => y * ((w ≫ fst Z.X C.X) ≫ z.hom.hom)⁻¹) hc.eq
    dsimp only at hc'
    rw [mul_inv_cancel_right] at hc'
    exact hc'.symm.trans (by group)
  · intro t u
    rw [AutomorphicAction.restrict_act]
    apply AutomorphicAction.hom_ext_of_local_quotient_lift q (t ≫ j.hom.hom)
    intro V b w hw
    obtain ⟨r,hr⟩ := SubgroupFunctor.mem_range.mp (hT V (hz V (w ≫ fst Z.X C.X)))
    have hv : (w ≫ snd Z.X C.X) ≫ p.hom.hom = (r⁻¹ * (b ≫ t)) ≫ j.hom.hom := by
      rw [MonObj.mul_comp,GrpObj.inv_comp,hr,Category.assoc b t,hw,hm,inv_mul_cancel_left]
    let v := hsq.lift _ _ hv
    have hv' : v ≫ i.hom.hom = w ≫ snd Z.X C.X := hsq.lift_fst _ _ hv
    rw [B.naturality,hw,hB,← hv',← Category.assoc b u,← MonObj.mul_comp,
      mul_comm,MonObj.mul_comp,mul_inv_cancel_right]
  · intro u c
    have hv : (u ≫ d.hom.hom) ≫ j.hom.hom =
        lift (1 : X ⟶ Z.X) (u ≫ i.hom.hom) ≫ q.hom.hom := by
      rw [hq,comp_subgroupMultiplication,MonObj.one_comp,one_mul,Category.assoc,Category.assoc,hsq.w]
    rw [AutomorphicAction.restrict_act,hv,hB,lift_snd]

end Descent

end TorusConjugation

open CommutatorCoverImage in
/-- Lift the action on all test schemes before evaluating at the base field. -/
theorem TorusConjugation.exists_action {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : Choice k G) :
    ∃ A : AutomorphicAction a.torus.toGrp a.cover,
      ∀ {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))},
        (∀ (t : X ⟶ a.torus.X) (c : X ⟶ a.cover.X),
          A.act t c ≫ (a.covering ≫ a.derivedInclusion).hom.hom =
            (t ≫ a.inclusion.hom.hom) * (c ≫ (a.covering ≫ a.derivedInclusion).hom.hom) *
              (t ≫ a.inclusion.hom.hom)⁻¹) ∧
        (∀ (t : X ⟶ a.torus.X) (u : X ⟶ a.scTorus.X),
          A.act t (u ≫ a.scInclusion.hom.hom) = u ≫ a.scInclusion.hom.hom) ∧
        (∀ (u : X ⟶ a.scTorus.X) (c : X ⟶ a.cover.X),
          A.act (u ≫ (CommGroupScheme.groupHom a.scToTorus).hom.hom) c =
            (u ≫ a.scInclusion.hom.hom) * c * (u ≫ a.scInclusion.hom.hom)⁻¹) := by
  have h := a.isCover
  have hG := h.isConnectedReductive
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  obtain ⟨R,i,hRaff,hRlft,-,-,hi,hsurj⟩ :=
    reductiveCentralTorusSurjectivity k G a.derived a.derivedInclusion hG h.isDerivedSubgroup
  let q := coverMultiplication (d := a.derivedInclusion) (π := a.covering) i hi
  have hqd : q.hom.hom = (R.toGrp.X ◁ a.covering.hom.hom) ≫
      subgroupProductMap i a.derivedInclusion := by
    change subgroupMultiplication i (a.covering ≫ a.derivedInclusion) = _
    rw [subgroupMultiplication,subgroupProductMap,MonObj.comp_mul,whiskerLeft_fst_assoc,
      whiskerLeft_snd_assoc]
    rfl
  have : Surjective a.covering.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.surjective
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    (inferInstance : MorphismProperty.IsMultiplicative @Surjective.{u}).toIsStableUnderComposition
  have : Surjective (R.toGrp.X ◁ a.covering.hom.hom).left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u}) (inferInstance : Surjective (𝟙 _))
      (inferInstance : Surjective a.covering.hom.hom.left) (by simp) (Over.w a.covering.hom.hom).symm
  have : Surjective q.hom.hom.left := by
    have : Surjective (subgroupProductMap i a.derivedInclusion).left := ⟨hsurj⟩
    rw [hqd,Over.comp_left]
    infer_instance
  have : IsAffineHom R.toGrp.X.hom := hRaff
  have : LocallyOfFiniteType R.toGrp.X.hom := hRlft
  have := hC.isAffineHom
  have := hC.smooth
  have := hG.smooth
  have := hG.isAffineHom
  have : Flat q.hom.hom.left :=
    subgroupMultiplication_flat_of_surjective i (a.covering ≫ a.derivedInclusion)
      (commute_of_isCentral i hi) (by assumption)
  have : IsAffineHom (R.toGrp.X ⊗ a.cover.X).hom := SecondCenter.isAffineHom_tensor _ _
  have : IsAffine (R.toGrp.X ⊗ a.cover.X).left := isAffine_of_isAffineHom (R.toGrp.X ⊗ a.cover.X).hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : QuasiCompact q.hom.hom.left := inferInstance
  have hq := isCentral_kernel_coverMultiplication h i hi
  have hT : center G ≤ SubgroupFunctor.range a.inclusion := by
    rw [← maximalTorusCentralizer k G hG a.torus a.inclusion a.isMaximal]
    exact center_le_torusCentralizer a.inclusion
  exact TorusConjugation.restrict (T := a.torus) (U := a.scTorus)
    (a.covering ≫ a.derivedInclusion) i q hi rfl hq a.inclusion a.scInclusion
    (CommGroupScheme.groupHom a.scToTorus) hT (subgroupIntersection_isPullback _ _)

/-- The maximal torus acts algebraically on the simply connected cover of the
    derived group, with the required continuous action on field points. -/
theorem torusConjugation : TorusConjugationStatement.{u} := by
  intro k _ _ _ G a
  obtain ⟨A,hA⟩ := TorusConjugation.exists_action a
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  obtain ⟨h₁,h₂,h₃⟩ := hA (X := (algSpec (CommRingCat.of k)).obj (.op (CommAlgCat.of k k)))
  refine ⟨A,?_,h₁,h₂,fun u => MulEquiv.ext (h₃ u)⟩
  let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  have := a.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact TorusConjugation.continuous_action a.torus.toGrp a.cover (CommAlgCat.of k k) A

end Langlands.Endoscopy.Cover
