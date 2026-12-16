import Langlands.GroupScheme.TorsorPatchSection

/-! # Change of the two pieces and the overlap of a torsor patch -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Patch

variable {S : Scheme.{u}} (G : GroupScheme S)
  {U D K U' D' K' : Over S} (i : K ⟶ U) (j : K ⟶ D) (i' : K' ⟶ U') (j' : K' ⟶ D')

/-- A map from a new span to the original span in the slice over `S`.
The two commuting squares need not be cartesian. -/
structure Refinement where
  u : U' ⟶ U
  d : D' ⟶ D
  k : K' ⟶ K
  left : i' ≫ u = k ≫ i
  right : j' ≫ d = k ≫ j

namespace Refinement

variable {i j i' j'}

/-- The change of order of the two restrictions on a commuting square. -/
def square (u : U' ⟶ U) (k : K' ⟶ K) (h : i' ≫ u = k ≫ i) :
    reindex G u ⋙ reindex G i' ≅ reindex G i ⋙ reindex G k :=
  reindexComp G i' u ≪≫ eqToIso (congrArg (reindex G) h) ≪≫ (reindexComp G k i).symm

@[reassoc] private lemma eq_fst (f g : K' ⟶ U) (h : f = g) (P : Fiber G U) :
    ((eqToIso (congrArg (reindex G) h)).hom.app P).iso.hom.left ≫ projection G g P =
      projection G f P := by
  subst g
  exact Category.id_comp _

@[reassoc] private lemma comp_inv_fst (k : K' ⟶ K) (i : K ⟶ U) (P : Fiber G U) :
    ((reindexComp G k i).inv.app P).iso.hom.left ≫ projection G k ((reindex G i).obj P) ≫
      projection G i P = projection G (k ≫ i) P := by
  rw [← reindexComp_projection]
  exact ((Over.forget K'.left).mapIso (reindexCompHom G k i P).iso).inv_hom_id_assoc _

@[reassoc] lemma square_fst (u : U' ⟶ U) (k : K' ⟶ K) (h : i' ≫ u = k ≫ i)
    (P : Fiber G U) :
    ((square G u k h).hom.app P).iso.hom.left ≫
      projection G k ((reindex G i).obj P) ≫ projection G i P =
    projection G i' ((reindex G u).obj P) ≫ projection G u P := by
  change (((reindexCompHom G i' u P).iso.hom.left ≫
    ((eqToIso (congrArg (reindex G) h)).hom.app P).iso.hom.left) ≫
    ((reindexComp G k i).inv.app P).iso.hom.left) ≫ _ = _
  rw [Category.assoc, comp_inv_fst, Category.assoc, eq_fst G _ _ h, reindexComp_projection]

@[reassoc] lemma square_inv_fst (u : U' ⟶ U) (k : K' ⟶ K) (h : i' ≫ u = k ≫ i)
    (P : Fiber G U) :
    ((square G u k h).inv.app P).iso.hom.left ≫
      projection G i' ((reindex G u).obj P) ≫ projection G u P =
    projection G k ((reindex G i).obj P) ≫ projection G i P := by
  rw [← square_fst G u k h]
  have he : ((square G u k h).inv.app P).iso.hom.left ≫
      ((square G u k h).hom.app P).iso.hom.left = 𝟙 _ :=
    congrArg (fun a => a.iso.hom.left) ((square G u k h).inv_hom_id_app P)
  rw [← Category.assoc, he, Category.id_comp]

variable (r : Refinement i j i' j')

/-- Restrict a patch along a map of spans. -/
def pull : Patch G i j ⥤ Patch G i' j' where
  obj A := ⟨(reindex G r.u).obj A.P, (reindex G r.d).obj A.Q,
    (square G r.u r.k r.left).hom.app A.P ≫ (reindex G r.k).map A.e ≫
      (square G r.d r.k r.right).inv.app A.Q⟩
  map {A B} v := ⟨(reindex G r.u).map v.f, (reindex G r.d).map v.g, by
    have h₁ := (square G r.u r.k r.left).hom.naturality v.f
    have h₂ := (square G r.d r.k r.right).inv.naturality v.g
    simp only [Functor.comp_map] at h₁ h₂
    dsimp only
    rw [← Category.assoc, h₁]
    simp only [Category.assoc]
    rw [← h₂, ← Category.assoc ((reindex G r.k).map _), ← Functor.map_comp, v.comm,
      Functor.map_comp, Category.assoc]⟩
  map_id A := Hom.ext ((reindex G r.u).map_id A.P) ((reindex G r.d).map_id A.Q)
  map_comp v w := Hom.ext ((reindex G r.u).map_comp v.f w.f) ((reindex G r.d).map_comp v.g w.g)

@[reassoc] lemma pull_e_fst (A : Patch G i j) :
    ((pull G r).obj A).e.iso.hom.left ≫ projection G j' ((reindex G r.d).obj A.Q) ≫
        projection G r.d A.Q =
      ((square G r.u r.k r.left).hom.app A.P).iso.hom.left ≫
        projection G r.k ((reindex G i).obj A.P) ≫ A.e.iso.hom.left ≫ projection G j A.Q := by
  change (((square G r.u r.k r.left).hom.app A.P).iso.hom.left ≫
    ((reindex G r.k).map A.e).iso.hom.left ≫
    ((square G r.d r.k r.right).inv.app A.Q).iso.hom.left) ≫ _ = _
  rw [Category.assoc, Category.assoc, square_inv_fst, reindex_map_projection_assoc]

@[reassoc] lemma comparison_fst (u : U' ⟶ U) (P : FppfTorsor G) :
    ((restrictComparison G u).hom.app P).iso.hom.left ≫ Limits.pullback.fst P.X.hom U'.hom =
      projection G u (P.pullback U.hom) ≫ Limits.pullback.fst P.X.hom U.hom :=
  P.pullbackComparison_hom_fst U.hom u.left U'.hom (Over.w u)

private lemma reindex_comparison_fst (u : U' ⟶ U) (f : K' ⟶ U') (P : FppfTorsor G) :
    ((reindex G f).map ((restrictComparison G u).hom.app P)).iso.hom.left ≫
        projection G f (P.pullback U'.hom) ≫ Limits.pullback.fst P.X.hom U'.hom =
      projection G f ((reindex G u).obj (P.pullback U.hom)) ≫
        projection G u (P.pullback U.hom) ≫ Limits.pullback.fst P.X.hom U.hom :=
  (reindex_map_projection_assoc G f ((restrictComparison G u).hom.app P)
    (Limits.pullback.fst P.X.hom U'.hom)).trans
      (congrArg (projection G f ((reindex G u).obj (P.pullback U.hom)) ≫ ·)
        (comparison_fst G u P))

private lemma ext_global (P : FppfTorsor G) (j' : K' ⟶ D') {Y : Fiber G K'}
    {a b : Y ⟶ (reindex G j').obj (P.pullback D'.hom)}
    (h : a.iso.hom.left ≫ projection G j' (P.pullback D'.hom) ≫
         Limits.pullback.fst P.X.hom D'.hom =
       b.iso.hom.left ≫ projection G j' (P.pullback D'.hom) ≫
         Limits.pullback.fst P.X.hom D'.hom) : a = b := by
  apply hom_ext_projection G j'
  apply Limits.pullback.hom_ext
  · simpa only [Category.assoc] using h
  · have e : projection G j' (P.pullback D'.hom) ≫ Limits.pullback.snd P.X.hom D'.hom =
        ((reindex G j').obj (P.pullback D'.hom)).X.hom ≫ j'.left :=
      Limits.pullback.condition
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, ← Category.assoc,
      Over.w, Over.w]

/-- Refining the restrictions of a global torsor gives the restrictions of the
same torsor to the new pieces. -/
def restrictHom (P : FppfTorsor G) :
    (pull G r).obj ((restrictPatch G i j).obj P) ⟶ (restrictPatch G i' j').obj P where
  f := (restrictComparison G r.u).hom.app P
  g := (restrictComparison G r.d).hom.app P
  comm := by
    apply ext_global G P j'
    change (((reindex G i').map ((restrictComparison G r.u).hom.app P)).iso.hom.left ≫
        ((restrictPatch G i' j').obj P).e.iso.hom.left) ≫ _ =
      (((pull G r).obj ((restrictPatch G i j).obj P)).e.iso.hom.left ≫
        ((reindex G j').map ((restrictComparison G r.d).hom.app P)).iso.hom.left) ≫ _
    rw [Category.assoc, restrictPatch_e_fst, reindex_comparison_fst,
      Category.assoc, reindex_comparison_fst]
    exact (pull_e_fst_assoc G r ((restrictPatch G i j).obj P)
      (Limits.pullback.fst P.X.hom D.hom) |>.trans
        ((congrArg (fun x =>
            ((square G r.u r.k r.left).hom.app (P.pullback U.hom)).iso.hom.left ≫
              projection G r.k ((reindex G i).obj (P.pullback U.hom)) ≫ x)
          (restrictPatch_e_fst i j P)).trans
        (square_fst_assoc G r.u r.k r.left (P.pullback U.hom)
          (Limits.pullback.fst P.X.hom U.hom)))).symm

/-- Compatibility of the restriction functor with a change of the patch diagram. -/
def restrictIso : restrictPatch G i j ⋙ pull G r ≅ restrictPatch G i' j' :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (restrictHom G r P))
    (fun v => Hom.ext ((restrictComparison G r.u).hom.naturality v)
      ((restrictComparison G r.d).hom.naturality v))

end Refinement

end Langlands.GroupScheme.FppfTorsor.Patch
