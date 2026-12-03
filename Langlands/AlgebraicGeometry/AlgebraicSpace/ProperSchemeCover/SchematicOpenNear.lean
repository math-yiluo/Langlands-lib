import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.GenericFiniteness
import Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteAffineOpenRestriction
import Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteSurjectiveFiniteAffineNeighborhoodsDescentProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubfunctorImages
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotientReduction
import Langlands.AlgebraicGeometry.ProperFiniteNearCodimensionOne
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent

/-! # Schematic neighbourhoods from the finite locus of a Chow cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover

namespace ChowData

open FiniteAffineOpenRestriction OpenSubfunctorImages

variable {A : Type u} [CommRing A]

local notation "S" => Spec (CommRingCat.of A)

/-- An affine chart open over which the proper cover is finite maps into
a scheme open of the space, if the cover has affine neighbourhoods of finite sets. -/
theorem exists_schemeOpen_of_isFinite_restrict {X : AlgebraicSpace S} (D : ChowData X)
    (hAF : PointTopology.HasFiniteAffineNeighborhoods D.U.left)
    (V : D.W.left.Opens) (hV : IsAffineOpen V)
    (hf : _root_.AlgebraicGeometry.IsFinite (D.q₂.left ∣_ V)) :
    ∃ (T : Over S) (b : (schemeYoneda S).obj T ⟶ X.presheaf),
      IsOpenImmersion b ∧ ∃ c : openOver D.W V ⟶ T,
        (schemeYoneda S).map c ≫ b = (schemeYoneda S).map (openOverι D.W V) ≫ D.π := by
  let Y := schemeYoneda S
  let W₀ := openOver D.W V
  let i : W₀ ⟶ D.W := openOverι D.W V
  let a₀ : Y.obj W₀ ⟶ X.presheaf := Y.map i ≫ D.π
  have ha₀ : IsEtale a₀ := (isEtale_map i inferInstance).comp D.etale
  let B := (Subfunctor.range a₀).sheafify (fppfTopology S)
  let J : AlgebraicSpace S := ⟨⟨B.toFunctor, sheafify_range_isSheaf a₀ ha₀ X.toSheaf.property⟩,
    sheafify_range_isAlgebraicSpace a₀ ha₀ X.toSheaf.property D.separated⟩
  have hB : IsOpenImmersion B.ι := sheafify_range_open a₀ ha₀
  let a : Y.obj W₀ ⟶ J.presheaf := Subfunctor.toRangeSheafify (fppfTopology S) a₀
  have ha : IsEtale a := toRangeSheafify_isEtale a₀ ha₀
  have has : IsSurjective a := toRangeSheafify_isSurjective a₀ ha₀
  have haj : a ≫ B.ι = a₀ := by ext; rfl
  let U₀ := sourceOverOpen D.φ B hB
  let j : U₀ ⟶ D.U := toSource D.φ B hB
  let f : Y.obj U₀ ⟶ J.presheaf := toOpen D.φ B hB
  have hfsq : IsPullback f (Y.map j) B.ι D.φ := sourceOverOpen_square D.φ B hB
  have hfs : IsSurjective f := toOpen_isSurjective D.φ D.isSurjective_φ B hB
  have hj : _root_.AlgebraicGeometry.IsOpenImmersion j.left :=
    toSource_isOpenImmersion D.φ B hB
  let Q₀ := openOver D.Q (D.q₂.left ⁻¹ᵁ V)
  let k : Q₀ ⟶ D.Q := openOverι D.Q (D.q₂.left ⁻¹ᵁ V)
  let p : Q₀ ⟶ W₀ := Over.homMk (D.q₂.left ∣_ V) (by
    change (D.q₂.left ∣_ V) ≫ V.ι ≫ D.W.hom =
      (D.q₂.left ⁻¹ᵁ V).ι ≫ D.Q.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w D.q₂])
  have hpsq : IsPullback p k i D.q₂ :=
    IsPullback.of_map_of_faithful (F := Over.forget S) (isPullback_morphismRestrict D.q₂.left V)
  have hw : IsPullback (Y.map p) (Y.map (k ≫ D.q₁)) a₀ D.φ := by
    change IsPullback (Y.map p) (Y.map (k ≫ D.q₁)) (Y.map i ≫ D.π) D.φ
    rw [Functor.map_comp]
    exact (hpsq.map Y).paste_vert (spacePullback_isPullback D.φ D.π).flip
  let v : Q₀ ⟶ U₀ := hB.rep.lift (Y.map p ≫ a) (k ≫ D.q₁)
    (by simpa only [Category.assoc, haj] using hw.w)
  have hv : Y.map v ≫ f = Y.map p ≫ a := hB.rep.lift_fst _ _ _
  have hvj : v ≫ j = k ≫ D.q₁ := hB.rep.lift_snd _ _ _
  have htest : IsPullback (Y.map p) (Y.map v) a f := by
    apply IsPullback.of_bot _ hv.symm hfsq
    rw [haj, ← Functor.map_comp, hvj]
    exact hw
  have : MorphismProperty.DescendsAlong @_root_.AlgebraicGeometry.IsFinite.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @_root_.AlgebraicGeometry.IsFinite
  have hfinite : IsFinite f :=
    relative_of_isEtale_isSurjective @_root_.AlgebraicGeometry.IsFinite
      (J.representable_from_scheme f) ha has (Y.map v) p htest.flip hf
  have : IsAffine W₀.left := hV
  have hJc : IsQuasiCompact J := IsQuasiCompact.of_atlas a ha has inferInstance
  have hJsep : IsSeparated J := isClosedImmersion_diag_subfunctor D.separated B
  have hJqs : IsQuasiSeparated J :=
    HenselianFinitePointProperProof.isQuasiSeparated_of_isSeparated hJsep
  have hUAF : PointTopology.HasFiniteAffineNeighborhoods U₀.left :=
    PointTopology.hasFiniteAffineNeighborhoods_of_isOpenImmersion j.left hAF
  obtain ⟨T, -, ⟨ρ⟩⟩ := finiteSurjectiveFiniteAffineNeighborhoodsDescent
    A U₀ J (homMk f) hJc hJqs hUAF hfinite hfs
  obtain ⟨c, hc⟩ := Y.map_surjective (a ≫ ρ.inv)
  refine ⟨T, ρ.hom ≫ B.ι, IsOpenImmersion.iso_comp ρ hB, c, ?_⟩
  rw [hc, Category.assoc, Iso.inv_hom_id_assoc]
  exact haj

end ChowData

/-- The image of a point with local dimension at most one on an affine étale atlas
of a separated algebraic space over a Noetherian affine base has a scheme open
neighbourhood. An open neighbourhood on the atlas factors through this scheme open. -/
def AffineAtlasSchematicOpenInCodimensionOneStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (X : AlgebraicSpace (Spec (CommRingCat.of A))) (W : Over (Spec (CommRingCat.of A)))
    [IsAffine W.left] [LocallyOfFiniteType W.hom]
    (π : (schemeYoneda _).obj W ⟶ X.presheaf),
    IsSeparated X → IsEtale π → IsSurjective π →
    ∀ (y : W.left) [Ring.KrullDimLE 1 (W.left.presheaf.stalk y)],
      ∃ (V : W.left.Opens) (T : Over (Spec (CommRingCat.of A)))
        (b : (schemeYoneda _).obj T ⟶ X.presheaf),
        y ∈ V ∧ IsOpenImmersion b ∧ ∃ c : openOver W V ⟶ T,
          (schemeYoneda _).map c ≫ b = (schemeYoneda _).map (openOverι W V) ≫ π

/-- Scheme opens exist near points of codimension at most one on an affine atlas. -/
theorem affineAtlasSchematicOpenInCodimensionOne :
    AffineAtlasSchematicOpenInCodimensionOneStatement.{u} := by
  intro A _ _ X W _ _ π hX hπe hπs y _
  let D₀ := ChowData.ofAffineAtlas hX π hπe hπs
  let D := D₀.val
  have h₀ : Etale (D.P.pr 0).left :=
    ((ChartFibrePower.fin_properties hπe D.n).2 0)
  have : QuasiCompact D.P.obj.hom := quasiCompact_chartFibrePower_fin hX hπe D.n
  have : IsAffine D.W.left := ‹IsAffine W.left›
  have : LocallyOfFiniteType D.W.hom := ‹LocallyOfFiniteType W.hom›
  have hnoeth : IsLocallyNoetherian D.W.left := LocallyOfFiniteType.isLocallyNoetherian D.W.hom
  have : Ring.KrullDimLE 1 (D.W.left.presheaf.stalk y) :=
    ‹Ring.KrullDimLE 1 (W.left.presheaf.stalk y)›
  obtain ⟨V, hyV, hV, hf⟩ :=
    exists_isFinite_morphismRestrict_of_finite_generic_residueFieldMap
      D.q₂.left (D.finite_residueFieldMap_q₂ h₀) y
  obtain ⟨T, b, hb, c, hc⟩ := D.exists_schemeOpen_of_isFinite_restrict D₀.property V hV hf
  exact ⟨V, T, b, hyV, hb, c, hc⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover
