import Langlands.AlgebraicGeometry.AlgebraicSpace.ClosedPointChartRepresentability
import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceTranslation
import Langlands.AlgebraicGeometry.AlgebraicSpace.PointLiftedOpenCharts
import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.SchematicOpenNear
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Scheme representability of smooth separated group spaces over algebraically closed fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open ProperSchemeCover GroupSpaceTranslation

/-- Structural properties of a representing scheme follow from a smooth
quasi-compact atlas and the closed diagonal of the presheaf. -/
theorem smooth_separated_quasiCompact_of_representableBy
    {S : Scheme.{u}} [IsAffine S] {F : Presheaf S} {W P : Over S}
    (e : F.RepresentableBy P) (hsep : IsClosedImmersion (Limits.diag F))
    (a : (schemeYoneda S).obj W ⟶ F) (ha : IsEtale a) (hs : IsSurjective a)
    [Smooth W.hom] [QuasiCompact W.hom] :
    Smooth P.hom ∧ _root_.AlgebraicGeometry.IsSeparated P.hom ∧ QuasiCompact P.hom := by
  obtain ⟨b, -, hb, hbs⟩ := exists_atlas_map_of_representableBy e a ha hs
  have : Smooth (b.left ≫ P.hom) := by rw [Over.w b]; infer_instance
  have hsm : Smooth P.hom := smooth_of_smooth_of_surjective_of_smooth_comp b.left P.hom
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace W.hom
  have : CompactSpace P.left := ⟨by
    rw [← Set.range_eq_univ.mpr hbs.surj]
    exact isCompact_range b.left.continuous⟩
  exact ⟨hsm, isSeparated_of_representableBy e hsep, inferInstance⟩

/-- A smooth separated group space with a quasi-compact atlas over an
algebraically closed field is represented by a smooth separated scheme of finite type. -/
def AlgClosedFieldGroupSpaceSchemeStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    (G : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u + 1}),
    Nonempty (G ⋙ forget GrpCat.{u + 1} ≅ X.presheaf) →
    IsSeparated X → HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) X →
    ∃ P : Over (Spec (CommRingCat.of k)),
      Smooth P.hom ∧ _root_.AlgebraicGeometry.IsSeparated P.hom ∧ QuasiCompact P.hom ∧
        Nonempty (X.presheaf.RepresentableBy P)

/-- Translate a scheme open that meets a rational atlas point to all closed
atlas points, then glue the open scheme charts. -/
theorem algClosedFieldGroupSpaceScheme : AlgClosedFieldGroupSpaceSchemeStatement.{u} := by
  intro k _ _ X G ⟨α⟩ hsep hatlas
  let S := Spec (CommRingCat.of k)
  let Y := schemeYoneda S
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  obtain ⟨W, a, hW, ha, hs, hsm⟩ :=
    FinitePresentationEtaleAtlas.exists_affine_atlas_of_zariskiLocalAtSource @Smooth hatlas
  obtain ⟨x, -⟩ := exists_atlas_point_above α a ha hs
    (T := baseTest S) (IsLocalRing.closedPoint k)
  let C : irreducibleComponents W.left :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let η := genericPoints.ofComponent C
  have : IsReduced W.left := SmoothReducedProof.isReduced_of_smooth_over_field k W.left W.hom
  have : Ring.KrullDimLE 1 (W.left.presheaf.stalk η.1) := Ring.krullDimLE_iff.mpr (by
    rw [ringKrullDim_eq_zero_of_isField
      (isField_stalk_of_closure_mem_irreducibleComponents W.left η.1 η.2)]
    simp)
  obtain ⟨V, T, b, hηV, hb, c, hc⟩ :=
    affineAtlasSchematicOpenInCodimensionOne k X W a hsep ha hs η.1
  obtain ⟨p, hpV⟩ := ClosedRationalPoints.exists_rationalPoint_mem V ⟨η.1, hηV⟩
  obtain ⟨pV, hp⟩ := exists_lift_openImmersion (openOverι W V) p (by
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [hz]
    change p.left (IsLocalRing.closedPoint k) ∈ Set.range V.ι
    rwa [Scheme.Opens.range_ι])
  let v : baseTest S ⟶ T := pV ≫ c
  have hp' : Y.map v ≫ b = Y.map (toBaseTest (baseTest S) ≫ p) ≫ a := by
    have hid : toBaseTest (baseTest S) = 𝟙 (baseTest S) := Over.OverMorphism.ext rfl
    rw [hid, Category.id_comp]
    change Y.map (pV ≫ c) ≫ b = Y.map p ≫ a
    rw [Functor.map_comp_assoc, hc, ← Functor.map_comp_assoc, hp]
  obtain ⟨P, ⟨e⟩⟩ := representableBy_of_closed_point_charts a ha hs (by
    intro y hy
    obtain ⟨q, hq⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed y hy
    obtain ⟨b', hb', hq'⟩ := exists_translated_chart α a b hb p q v hp'
    have hid : toBaseTest (baseTest S) = 𝟙 (baseTest S) := Over.OverMorphism.ext rfl
    rw [hid, Category.id_comp] at hq'
    refine ⟨T, b', hb', ?_⟩
    exact mem_residueField_of_point_lift (OpenSubfunctorLifting.range_open b' hb') a q
      (Y.map v ≫ Subfunctor.toRange b')
      (by rw [Category.assoc, Subfunctor.toRange_ι]; exact hq')
      (IsLocalRing.closedPoint k) y hq)
  have : QuasiCompact W.hom := inferInstance
  obtain ⟨hPsm, hPsep, hPqc⟩ := smooth_separated_quasiCompact_of_representableBy e hsep a ha hs
  exact ⟨P, hPsm, hPsep, hPqc, ⟨e⟩⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace
