import Langlands.Endoscopy.Weighted.ToralConjugation
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Proof of the conjugation of the centralizer by a specified geometric Levi point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open RationalLie
open scoped CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  (M : GroupScheme (Spec (CommRingCat.of F)))

/-- The constant point of `sectionOver K g` on the coefficient test is `g`. -/
theorem affineBaseChangeEquiv_constantPoint_sectionOver (g : Points K M) :
    Lie.affineBaseChangeEquiv F K M K
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj M).constantPoint (sectionOver K g)
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)))) = g := by
  let MK := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
  have h : MK.constantPoint (sectionOver K g)
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))) =
      AffineWeil.sectionsCoeffEquiv K MK (sectionOver K g) := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left]
    simp [GroupScheme.constantPoint]
    exact Category.id_comp _
  rw [h, sectionOver, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable [IsAffineHom M.X.hom]

local instance toralConjugationProof_baseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- On the base-changed group, the conjugate vector `Ad(g) x_K` is the image of the
extended vector `x_K` under the inner automorphism of the section `sectionOver K g`. -/
theorem kernelBaseChangeEquiv_symm_adjoint_extend (g : Points K M) (x : Space M) :
    (Lie.kernelBaseChangeEquiv F K M K).symm
        (GroupScheme.adjoint M K g (extend K M x).val).toMul =
      Lie.targetMap
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj M).innerIso (sectionOver K g)).hom K
        (Lie.kernelFieldExtension (K := K) M x.toMul) := by
  let MK := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
  let XK := Lie.kernelFieldExtension (K := K) M x.toMul
  apply (Lie.kernelBaseChangeEquiv F K M K).injective
  rw [MulEquiv.apply_symm_apply]
  apply Additive.ofMul.injective
  have h₁ : Additive.ofMul (Lie.targetMap (MK.innerIso (sectionOver K g)).hom K XK) =
      GroupScheme.adjoint MK K (MK.constantPoint (sectionOver K g) _) (Additive.ofMul XK) :=
    Lie.targetMapLinear_innerIso MK (sectionOver K g) K (Additive.ofMul XK)
  have h₂ := Lie.kernelBaseChangeLinearEquiv_adjoint F K M (A := K)
    (MK.constantPoint (sectionOver K g) _) (Additive.ofMul XK)
  rw [affineBaseChangeEquiv_constantPoint_sectionOver] at h₂
  have h₃ : Lie.kernelBaseChangeLinearEquiv F K M K (Additive.ofMul XK) = (extend K M x).val := by
    change Additive.ofMul (Lie.kernelBaseChangeEquiv F K M K
      ((Lie.kernelBaseChangeEquiv F K M K).symm (lieKernelMap M (Algebra.ofId F K) x.toMul))) =
        Additive.ofMul (lieKernelMap M (Algebra.ofId F K) x.toMul)
    rw [MulEquiv.apply_symm_apply]
  rw [h₃] at h₂
  change _ = Lie.kernelBaseChangeLinearEquiv F K M K
      (Additive.ofMul (Lie.targetMap (MK.innerIso (sectionOver K g)).hom K XK))
  rw [h₁, h₂]
  rfl

end Points

/-- Commutativity transports along an isomorphism of group schemes. -/
private theorem isCommMonObj_of_iso' {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    [IsCommMonObj H.X] : IsCommMonObj G.X := by
  apply (isCommMonObj_iff_isMulCommutative _).2
  intro U
  refine ⟨⟨fun x y => ?_⟩⟩
  apply (isoPointsEquiv e U).injective
  rw [map_mul, map_mul, mul_comm]

/-- **Toral conjugation.** Given that the base change of `j₀` is a maximal torus representing
the full centralizer of `Ad(g) x_K`, the centralizer of `x` is represented by a maximal torus
over `F`, and every representative of it is identified with `T₀` over `K` by a unique
isomorphism compatible with conjugation by `g`. -/
theorem toralConjugation {F K : Type u} [Field F] [Field K] [Algebra F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j₀ : T₀.toGrp ⟶ M) (x : Space M) (g : Points K M) :
    ToralConjugationStatement M T₀ j₀ x g := by
  intro hmax hfull
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let C := CommGroupScheme.baseChange b
  let MK := B.obj M
  let e := MK.innerIso (sectionOver K g)
  let XK := Lie.kernelFieldExtension (K := K) M x.toMul
  have hY := kernelBaseChangeEquiv_symm_adjoint_extend M g x
  -- `j₀_K` followed by `Int(g)⁻¹` represents the centralizer of `x_K`.
  have h₀ : (Lie.elementCentralizer MK XK).IsRepresentedBy (B.map j₀ ≫ e.inv) := by
    have h := hfull.comp_iso e.symm
    change SubgroupFunctor.IsRepresentedBy
      ((Lie.elementCentralizer MK ((Lie.kernelBaseChangeEquiv F K M K).symm
        (GroupScheme.adjoint M K g (extend K M x).val).toMul)).comap e.hom)
      (B.map j₀ ≫ e.inv) at h
    rw [hY, Lie.elementCentralizer_comap_iso] at h
    exact h
  -- The base change of a rational representative represents the centralizer of `x_K`.
  have hbc : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (i : H ⟶ M),
      (Lie.elementCentralizer M x.toMul).IsRepresentedBy i →
        (Lie.elementCentralizer MK XK).IsRepresentedBy (B.map i) := by
    intro H i hi
    rw [Lie.elementCentralizer_fieldBaseChange]
    exact hi.baseChange b
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  refine ⟨?_, ?_⟩
  · obtain ⟨D, i, hi, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable M x.toMul
    let E := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy (hbc i hi) h₀
    have hE : E.hom ≫ (B.map j₀ ≫ e.inv) = B.map i :=
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp (hbc i hi) h₀
    have hcomm : IsCommMonObj D.X := by
      apply isCommMonObj_of_baseChange b D
      have : IsCommMonObj (B.obj T₀.toGrp).X := (C.obj T₀).comm
      exact isCommMonObj_of_iso' E
    let T : CommGroupScheme (Spec (CommRingCat.of F)) := { D with comm := hcomm }
    refine ⟨T, i, ?_, hi⟩
    apply IsMaximalTorus.of_baseChange (K := K) hcl
    change IsMaximalTorus (T := C.obj T) (B.map i)
    rw [← hE]
    apply (IsMaximalTorus.iso_comp_iff (T' := C.obj T) (T := C.obj T₀) E _).mpr
    exact hmax.comp_iso e.symm
  · intro T j hj
    let E := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy (hbc j hj) h₀
    have hE : E.hom ≫ (B.map j₀ ≫ e.inv) = B.map j :=
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp (hbc j hj) h₀
    let c : C.obj T ≅ C.obj T₀ :=
      { hom := Additive.ofMul E.hom
        inv := Additive.ofMul E.inv
        hom_inv_id := congrArg Additive.ofMul E.hom_inv_id
        inv_hom_id := congrArg Additive.ofMul E.inv_hom_id }
    have hc : ConjugatesTori K j j₀ g c := by
      change E.hom ≫ B.map j₀ = B.map j ≫ e.hom
      rw [← hE, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨c, hc, ?_⟩
    intro c' hc'
    apply Iso.ext
    have h : CommGroupScheme.groupHom c'.hom ≫ B.map j₀ =
        CommGroupScheme.groupHom c.hom ≫ B.map j₀ :=
      hc'.trans hc.symm
    exact SubgroupFunctor.IsRepresentedBy.hom_ext hfull h

end Langlands.Endoscopy.Weighted.GeometricLie
