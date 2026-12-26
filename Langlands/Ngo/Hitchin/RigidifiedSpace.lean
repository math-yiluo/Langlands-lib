import Langlands.Ngo.Hitchin.RigidifiedYoneda
import Langlands.AlgebraicGeometry.AlgebraicSpace.SeparatedAddCommGroupSheafSchemeRepresentabilityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleAtlasFppfSheafProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldGroupClosedDiagonal
import Langlands.AlgebraicGeometry.AlgebraicSpace.AtlasIsoTransport
import Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentableTransport
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-! # Smooth space presentations of framed torsor classes over a field -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- An étale atlas from a smooth scheme, with immersed diagonal on the target.
The sheaf condition on the target is kept separate. -/
structure SmoothEtaleAtlas {S : Scheme.{u}}
    (F : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf S) where
  immersion : (MorphismProperty.inverseImage @IsImmersion.{u} (Over.forget S)).relative
    (schemeYoneda S) (diag F)
  chart : Over S
  smooth : Smooth chart.hom
  map : (schemeYoneda S).obj chart ⟶ F
  etale : IsEtale map
  surjective : IsSurjective map

namespace SmoothEtaleAtlas

variable {k : Type u} [Field k]
  {F : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf (Spec (.of k))}
  (U : SmoothEtaleAtlas F)

include U

/-- An immersed diagonal of an abelian group presheaf over a field is
closed in the presence of the atlas. -/
theorem closed (G : (Over (Spec (.of k)))ᵒᵖ ⥤ CommGrpCat.{u+1})
    (e : G ⋙ forget _ ≅ F) :
    Langlands.AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion (diag F) := by
  let H := G ⋙ CommGrpCat.toAddCommGrp
  let i : GroupIdentity.underlying H ≅ F := e
  have : MorphismProperty.RespectsIso @IsImmersion.{u} :=
    IsImmersion.isStableUnderBaseChange.respectsIso
  have hd := relative_diag_of_iso @IsImmersion i.symm U.immersion
  have := U.smooth
  have hc := GroupIdentity.isClosedImmersion_diag_of_etale_field_atlas H hd
    (U.map ≫ i.inv) (U.etale.comp_iso i.symm) (U.surjective.comp_iso i.symm)
  exact relative_diag_of_iso @_root_.AlgebraicGeometry.IsClosedImmersion i hc

/-- A smooth scheme representing a commutative group presheaf over a field
is obtained from the atlas and étale descent. -/
theorem representable (G : (Over (Spec (.of k)))ᵒᵖ ⥤ CommGrpCat.{u+1})
    (e : G ⋙ forget _ ≅ F)
    (hF : CategoryTheory.Presheaf.IsSheaf (Scheme.etaleTopology.over (Spec (.of k))) F) :
    ∃ Y : Over (Spec (.of k)), Smooth Y.hom ∧ IsSeparated Y.hom ∧
      Nonempty (F ≅ (schemeYoneda _).obj Y) := by
  have := U.smooth
  have hd := U.closed G e
  have hf := etaleAtlasFppfSheaf _ F hF hd.rep ⟨U.chart, U.map, U.etale, U.surjective⟩
  let L : FppfSheaf (Spec (.of k)) := ⟨F, hf⟩
  have hL : IsAlgebraicSpace _ L := ⟨hd.rep, U.chart, U.map, U.etale, U.surjective⟩
  obtain ⟨Y, hY, _, ⟨r⟩⟩ := separatedAddCommGroupSheafSchemeRepresentability k L
    (G ⋙ CommGrpCat.toAddCommGrp) ⟨e⟩ hL hd
    ⟨U.chart, U.map, U.etale, U.surjective, inferInstance⟩
  obtain ⟨b, _, hb, hs⟩ := exists_atlas_map_of_representableBy r U.map U.etale U.surjective
  have : Smooth (b.left ≫ Y.hom) := by rw [Over.w b]; infer_instance
  exact ⟨Y, Langlands.AlgebraicGeometry.smooth_of_smooth_of_surjective_of_smooth_comp b.left Y.hom,
    hY, ⟨((Functor.RepresentableBy.equivUliftYonedaIso _ Y) r).symm⟩⟩

end SmoothEtaleAtlas

namespace RigidifiedRepresentation

variable {B : Scheme.{u}} (X : Over B) {k : Type u} [Field k] {b : Spec (.of k) ⟶ B}
  {C : Over X.left} (J : CommGroupScheme C.left) (a : Parameter X C (Over.mk b)) (x : Over.mk b ⟶ X)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (U : SmoothEtaleAtlas (rigidifiedClasses X J a x))
  (h : CategoryTheory.Presheaf.IsSheaf (Scheme.etaleTopology.over (Spec (.of k)))
    (rigidifiedClasses X J a x)) (he : ∀ T, Function.Injective (markedEvaluation X J a x T))

/-- Over a field, an étale atlas by a smooth scheme, an immersed diagonal
and étale descent suffice once evaluation is injective. -/
def ofSpace : RigidifiedRepresentation X J a x :=
  let r := U.representable (rigidifiedGroups X J a x) (rigidifiedGroupsForget X J a x) h
  ofScheme X J a x r.choose r.choose_spec.2.2.some r.choose_spec.1 he

theorem ofSpace_separated : IsSeparated (ofSpace X J a x U h he).group.X.hom :=
  (U.representable (rigidifiedGroups X J a x) (rigidifiedGroupsForget X J a x) h).choose_spec.2.1

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
