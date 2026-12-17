import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # Conjugation of the centralizer by a specified geometric Levi point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open RationalLie
open scoped CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))}
  {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The coefficient point as a section of the group over the extension field. -/
def sectionOver (g : Points K M) : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) :=
  (AffineWeil.sectionsCoeffEquiv K _).symm ((Lie.affineBaseChangeEquiv F K M K).symm g)

/-- The isomorphism of geometric tori is induced by the given conjugator. -/
def ConjugatesTori (j : T.toGrp ⟶ M) (j₀ : T₀.toGrp ⟶ M) (g : Points K M)
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₀) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  CommGroupScheme.groupHom c.hom ≫ B.map j₀ = B.map j ≫ ((B.obj M).innerIso (sectionOver K g)).hom

/-- The conjugation identity on every affine test over the extension field. -/
theorem ConjugatesTori.apply {j : T.toGrp ⟶ M} {j₀ : T₀.toGrp ⟶ M} {g : Points K M}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₀}
    (h : ConjugatesTori K j j₀ g c) (A : Type u) [CommRing A] [Algebra K A]
    (t : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp) A) :
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    let gA := (B.obj M).constantPoint (sectionOver K g)
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A)))
    t ≫ (CommGroupScheme.groupHom c.hom).hom.hom ≫ (B.map j₀).hom.hom =
      gA * (t ≫ (B.map j).hom.hom) * gA⁻¹ := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  have hh := congrArg (fun f : B.obj T.toGrp ⟶ B.obj M => t ≫ f.hom.hom) h
  refine hh.trans ?_
  change t ≫ (B.map j).hom.hom ≫ _ = _
  rw [← Category.assoc]
  exact comp_innerIso_hom _ _ _ _

/-- The image under the pinned torus inclusion is the full centralizer of a
geometric Lie vector, on the base-changed group scheme. -/
def FullToralCentralizer (j₀ : T₀.toGrp ⟶ M) (y : lieKernel M K) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  (Lie.elementCentralizer (B.obj M) ((Lie.kernelBaseChangeEquiv F K M K).symm y)).IsRepresentedBy
    (B.map j₀)

/-- Starting with the geometric conjugator of a rational Lie vector, descend
its full maximal torus centralizer and identify any such model by that same point. -/
def ToralConjugationStatement {F K : Type u} [Field F] [Field K] [Algebra F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j₀ : T₀.toGrp ⟶ M) (x : Space M) (g : Points K M) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let C := CommGroupScheme.baseChange (algebraBaseMap F K)
  IsMaximalTorus (T := C.obj T₀) (B.map j₀) →
  FullToralCentralizer K j₀ (GroupScheme.adjoint M K g (extend K M x).val).toMul →
  (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ M),
    IsMaximalTorus j ∧ (Lie.elementCentralizer M x.toMul).IsRepresentedBy j) ∧
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ M),
    (Lie.elementCentralizer M x.toMul).IsRepresentedBy j →
      ∃! c : C.obj T ≅ C.obj T₀, ConjugatesTori K j j₀ g c

end Langlands.Endoscopy.Weighted.GeometricLie
