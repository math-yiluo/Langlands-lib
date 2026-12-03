import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothGroupFibreIdentityStatement
import Langlands.AlgebraicGeometry.AlgebraicSpace.PointedGroupChartField
import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupChartDifferenceRestriction
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubfunctorPoints
import Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFinitenessProof
import Langlands.AlgebraicGeometry.Descent.LocallyQuasiFiniteDescent.FlatImageSurjectivity

/-! # Constructing the open fibrewise identity subgroup -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open Langlands.AlgebraicGeometry.LocallyQuasiFiniteDescent
open Langlands.GroupScheme.IdentityComponent

namespace PointedGroupChart

variable {S : Scheme.{u}} [IsAffine S] {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}
variable (c : PointedGroupChart G)

private abbrev difference :
    (schemeYoneda S).obj (c.componentSource ⊗ c.componentSource) ⟶ G ⋙ forget GrpCat :=
  chartDifference c.componentMap

private theorem flatLFP_difference : (flatLFP S).relative (schemeYoneda S) c.difference := by
  have : Smooth c.componentSource.hom := c.componentSource_smooth
  exact flatLFP_relative_of_isSmooth (isSmooth_chartDifference c.componentMap c.componentMap_etale)

private def differenceImage : Subfunctor (G ⋙ forget GrpCat) :=
  (Subfunctor.range c.difference).sheafify (fppfTopology S)

private theorem differenceImage_open : IsOpenImmersion c.differenceImage.ι :=
  sheafify_range_open_of_flat c.difference c.flatLFP_difference

private theorem differenceImage_affineAtlas [IsLocallyNoetherian S]
    {U : Over S} (a : (schemeYoneda S).obj U ⟶ G ⋙ forget GrpCat)
    (ha : IsEtale a) (hs : IsSurjective a) [Smooth U.hom] :
    ∃ (V : Over S) (b : (schemeYoneda S).obj V ⟶ c.differenceImage.toFunctor),
      IsEtale b ∧ IsSurjective b ∧ Smooth V.hom ∧ IsAffine V.left := by
  let k := Subfunctor.toRangeSheafify (fppfTopology S) c.difference
  have hk : IsSurjective k := isSurjective_toRangeSheafify_of_flat _ c.flatLFP_difference
  have : CompactSpace c.componentSource.left := c.componentSource_compactSpace
  have : CompactSpace (c.componentSource ⊗ c.componentSource).left := inferInstanceAs
    (CompactSpace (Limits.pullback c.componentSource.hom c.componentSource.hom : Scheme.{u}))
  let hOpen := c.differenceImage_open
  let V := hOpen.rep.pullback a
  let b := hOpen.rep.fst a
  let p := hOpen.rep.snd a
  let := MorphismProperty.relative_isStableUnderBaseChange (F := schemeYoneda S)
    (MorphismProperty.inverseImage (@Etale.{u}) (Over.forget S))
  let := MorphismProperty.relative_isStableUnderBaseChange (F := schemeYoneda S)
    (MorphismProperty.inverseImage (@Surjective.{u}) (Over.forget S))
  have hbe : IsEtale b :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.inverseImage (@Etale.{u})
      (Over.forget S)).relative (schemeYoneda S)) (hOpen.rep.isPullback a).flip ha
  have hbs : IsSurjective b :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.inverseImage (@Surjective.{u})
      (Over.forget S)).relative (schemeYoneda S)) (hOpen.rep.isPullback a).flip hs
  have hp : _root_.AlgebraicGeometry.IsOpenImmersion p.left := hOpen.property_snd a
  have : Smooth V.hom := by
    rw [← Over.w p]
    infer_instance
  obtain ⟨V₀, j, hVa, hj, hjE, hjS⟩ :=
    ActionQuotientFiniteness.exists_affine_atlas_of_compactSpace b hbe hbs k hk
  refine ⟨V₀, (schemeYoneda S).map j ≫ b, hjE, hjS, ?_, hVa⟩
  rw [← Over.w j]
  infer_instance

private theorem mem_differenceImage_iff
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) {Q : Over (Spec (.of K))}
    (r : ((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q)
    [Smooth Q.hom] {V : Over (Spec (.of K))} (v : V ⟶ Q) :
    r.homEquiv v ∈ c.differenceImage.obj (op ((Over.map t).obj V)) ↔
      Set.range v.left ⊆ identitySet (representedGroup t r) := by
  have : Etale (restrictedChartHom t r c.componentMap).left :=
    etale_restrictedChartHom t r c.componentMap_etale
  obtain ⟨hSub, hUnit⟩ := c.range_restrictedComponentMap t r
  rw [differenceImage, mem_sheafifiedChartImage_iff t r c.difference c.flatLFP_difference,
    range_restrictedChartHom_difference t r c.componentMap,
    range_fieldChartDifference (representedGroup t r) _ hSub hUnit]

private theorem exists_fieldSubgroup
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) {Q : Over (Spec (.of K))}
    (r : ((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q)
    [Smooth Q.hom] :
    let V := (Over.map t).obj (Over.mk (𝟙 (Spec (.of K))))
    ∃ J : Subgroup (G.obj (op V)), c.differenceImage.obj (op V) =
      (J : Set (G.obj (op V))) := by
  let H := representedGroup t r
  let : GrpObj Q := H.grp
  let V := Over.mk (𝟙 (Spec (.of K)))
  let h := representedGroupHom t r V
  have hmem (x : Langlands.GroupScheme.rationalPoints H) :
      r.homEquiv x ∈ c.differenceImage.obj (op ((Over.map t).obj V)) ↔
        x ∈ rationalIdentityKernel H := by
    rw [c.mem_differenceImage_iff t r, mem_rationalIdentityKernel_iff_mem_identitySet]
    constructor
    · exact fun hx => hx (Set.mem_range_self (IsLocalRing.closedPoint K))
    · rintro hx _ ⟨y, rfl⟩
      rw [show y = IsLocalRing.closedPoint K from
        @Subsingleton.elim (Spec (.of K)) _ _ _]
      exact hx
  refine ⟨(rationalIdentityKernel H).map h, ?_⟩
  ext x
  constructor
  · intro hx
    let y := r.homEquiv.symm x
    have hy : r.homEquiv y = x := Equiv.apply_symm_apply _ _
    exact ⟨y, (hmem y).mp (hy.symm ▸ hx), hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).mpr hy

private theorem exists_pointSubgroup
    (hRep : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ S),
      ∃ Q : Over (Spec (.of K)), Smooth Q.hom ∧
        Nonempty (((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q))
    (T : Over S) :
    ∃ J : Subgroup (G.obj (op T)), c.differenceImage.obj (op T) = (J : Set (G.obj (op T))) := by
  classical
  let t (s : T.left) := T.left.fromSpecResidueField s ≫ T.hom
  let V (s : T.left) := (Over.map (t s)).obj (Over.mk (𝟙 (Spec (T.left.residueField s))))
  let p (s : T.left) : V s ⟶ T :=
    Over.homMk (T.left.fromSpecResidueField s) (by simp [V, t])
  have hJ (s : T.left) : ∃ J : Subgroup (G.obj (op (V s))),
      c.differenceImage.obj (op (V s)) = (J : Set (G.obj (op (V s)))) := by
    obtain ⟨Q, hsm, ⟨r⟩⟩ := hRep (T.left.residueField s) (t s)
    exact c.exists_fieldSubgroup (t s) r
  choose J hmemJ using hJ
  refine ⟨⨅ s : T.left, (J s).comap (G.map (p s).op).hom, ?_⟩
  ext x
  change x ∈ c.differenceImage.obj (op T) ↔
    x ∈ ⨅ s : T.left, (J s).comap (G.map (p s).op).hom
  rw [Subgroup.mem_iInf]
  constructor
  · intro hx s
    change G.map (p s).op x ∈ (J s : Set (G.obj (op (V s))))
    rw [← hmemJ s]
    exact c.differenceImage.map (p s).op hx
  · intro hx
    refine OpenSubfunctorPoints.mem_of_jointly_surjective c.differenceImage_open p ?_ x ?_
    · intro s
      exact ⟨s, IsLocalRing.closedPoint (T.left.residueField s),
        T.left.fromSpecResidueField_apply s _⟩
    · intro s
      rw [hmemJ s]
      exact hx s

end PointedGroupChart

/-- The fibrewise identity subgroup over a noetherian local spectrum is the
open sheafified image of the difference from a quasi-compact pointed chart. -/
theorem smoothGroupFibreIdentity : SmoothGroupFibreIdentityStatement.{u} := by
  intro R _ _ _ G F hAtlas hRep
  obtain ⟨U, a, ha, hs, hsm⟩ := hAtlas
  obtain ⟨c⟩ := nonempty_pointedGroupChart_of_atlas a ha hs
  refine ⟨c.differenceImage, c.differenceImage_open, fun T => c.exists_pointSubgroup hRep T.unop,
    c.differenceImage_affineAtlas a ha hs, ?_⟩
  intro K _ t Q r hQ V v
  let : GrpObj Q := (representedGroup t r).grp
  have hUnit :
      (r.homEquiv.symm (1 : G.obj (op ((Over.map t).obj
        (Over.mk (𝟙 (Spec (.of K)))))))).left (IsLocalRing.closedPoint K) =
          identityPoint (representedGroup t r) := by
    rw [representedGroup_homEquiv_symm_one]
    change (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Q).left (IsLocalRing.closedPoint K) = _
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rfl
  rw [hUnit]
  exact c.mem_differenceImage_iff t r v

end Langlands.AlgebraicGeometry.AlgebraicSpace
