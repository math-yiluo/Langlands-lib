import Langlands.GroupScheme.Loop.SpringerRegularOrbit
import Langlands.GroupScheme.OrbitFrameTorsorProof
import Langlands.Ngo.Hitchin.GerbeFrames

/-! # The full local Picard orbit under smooth local conjugacy -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
open Langlands.Ngo.Hitchin.DiscProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Langlands.GroupScheme.Loop.SpringerDatum
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
attribute [local instance] TwistBaseChange.action

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {D : SpringerDatum G} (hc : FieldConjugacy G D.V)

include hc in
private theorem localReferenceFrame {x : Framed G A} (s : D.Sections x) (t : x.P.X.left) :
    ∃ (W : Over (discSpec A).left) (j : W ⟶ x.P.X), Smooth j.left ∧ t ∈ Set.range j.left ∧
      ∃ p : W ⟶ x.P.X, s.IsReferenceFrame p := by
  let d := (discSpec A).hom
  let z := SectionMap.value s.val (𝟙 x.P.X)
  obtain ⟨U, i, hi, ht, g, hg⟩ := hc z (toUnit _ ≫ D.gamma) t
  let W := Over.mk (i.left ≫ x.P.X.hom)
  let j : W ⟶ x.P.X := Over.homMk i.left rfl
  let l : (Over.map d).obj W ⟶ U := Over.homMk (𝟙 _) (by
    rw [Category.id_comp, ← Over.w i]
    exact (Category.assoc _ _ _).symm)
  have hl : l ≫ i = (Over.map d).map j := Over.OverMorphism.ext (Category.id_comp _)
  have he := congrArg (l ≫ ·) hg
  rw [ModObj.comp_smul, ← Category.assoc l i z, hl, comp_toUnit_assoc, comp_toUnit_assoc] at he
  let b := (baseChangePointsEquiv d G W).symm (l ≫ g)
  have hb : point d G.X W b = l ≫ g := (baseChangePointsEquiv d G W).apply_symm_apply _
  refine ⟨W, j, hi, ht, b • j, ?_⟩
  unfold Sections.IsReferenceFrame
  rw [SectionMap.value_smul, hb]
  have hj := SectionMap.value_comp s.val j (𝟙 _)
  rw [Category.comp_id] at hj
  rw [hj]
  exact he

include hc in
/-- Smooth local conjugacy supplies the local frames for all sections, even
before imposing a regularity condition on the section. -/
theorem localFrames_of_fieldConjugacy : D.LocalFrames := by
  intro A x s _
  choose W j hj h p hp using localReferenceFrame hc s
  have hf (t : x.P.X.left) : Flat (W t).hom := by rw [← Over.w (j t)]; infer_instance
  have hl (t : x.P.X.left) : LocallyOfFinitePresentation (W t).hom := by
    rw [← Over.w (j t)]; infer_instance
  have hs : Surjective (sigmaOver W).hom := by
    constructor
    intro v
    obtain ⟨t,rfl⟩ := (inferInstance : Surjective x.P.X.hom).surj v
    obtain ⟨w,hw⟩ := h t
    exact ⟨(sigmaOverι W t).left w, by
      rw [← Scheme.Hom.comp_apply, Over.w, ← Over.w (j t), Scheme.Hom.comp_apply, hw]⟩
  refine ⟨sigmaOver W, IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hf,
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) hl, hs,
    sigmaOverDesc W p, (s.isReferenceFrame_iff _).mpr ?_⟩
  apply Over.OverMorphism.ext
  apply Sigma.hom_ext
  intro t
  have e : sigmaOverι W t ≫ sigmaOverDesc W p ≫ s.val.hom =
      sigmaOverι W t ≫ sigmaOverDesc W p ≫ Sections.referenceValue D x := by
    rw [ι_desc_assoc, ι_desc_assoc]
    exact (s.isReferenceFrame_iff _).mp (hp t)
  exact congrArg Over.Hom.left e

namespace CentralizerFamily
variable {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
  (F : D.CentralizerFamily J χ) [IsSeparated C.hom] [IsSeparated D.V.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsCommMonObj J.X]
  (hθ : IsOrbitStabilizer F.hom D.gamma) (hr : D.regular = ⊤)

/-- When the entire field space is regular, the orbit of the trivial modification
is a bijection onto the full fibre. -/
def fullOrbit (A : CommAlgCat.{u} k) : Grassmannian J A ≃ D.fibre.toFunctor.obj A := by
  have hreg : D.ReferenceRegular := by intro W g; rw [hr]; exact Set.subset_univ _
  have hi : Function.Bijective (D.regularInclusion.app A) := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun z : D.fibre.toFunctor.obj A => z.val) h), ?_⟩
    rintro ⟨_, x, s, rfl, _⟩
    exact ⟨⟨_, x, s, rfl, fun _ => by rw [hr]; trivial⟩, rfl⟩
  exact (Equiv.ofBijective _ (F.regularOrbit_bijective hreg orbitFrameTorsor hθ
    (localFrames_of_fieldConjugacy hc) A)).trans (Equiv.ofBijective _ hi)

theorem fullOrbit_mul (p q : (Picard.functorOfTwists twistedTorsorStatement J).obj A) :
    F.fullOrbit hc hθ hr A (p * q) = (F.action Set.univ A).smul p (F.fullOrbit hc hθ hr A q) := by
  have hreg : D.ReferenceRegular := by intro W g; rw [hr]; exact Set.subset_univ _
  exact (congrArg (D.regularInclusion.app A) (F.regularOrbit_mul hreg p q)).trans
    (F.regularInclusion_smul p _)

theorem fullOrbit_unit :
    (F.fullOrbit hc hθ hr A (Picard.unit J A)).val = Picard.unit G A := by
  have hreg : D.ReferenceRegular := by intro W g; rw [hr]; exact Set.subset_univ _
  exact congrArg (fun z : D.regularPart.toFunctor.obj A => z.val)
    ((F.action D.regular A).one_smul (regularUnit hreg A))

end CentralizerFamily
end Langlands.GroupScheme.Loop.SpringerDatum
