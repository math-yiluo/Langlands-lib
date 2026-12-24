import Langlands.Stabilization.Geometric.Descent.CentralQuotientFamily
import Langlands.Stabilization.Geometric.GlobalMaps

/-! # Localization of the quotient by an induced central torus -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.QuotientFrame

open GroupScheme

section Fields

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {H : MultipleGroup F} {J : MultipleGroup K} (W : CentralTorus H) (V : CentralTorus J)
    (l : Localization H J)
    (e : (GroupScheme.baseChange (algebraBaseMap F K)).obj W.Z.toGrp ≅ V.Z.toGrp)
    (he : ∀ i, e.hom ≫ V.embed (l.index i) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (W.embed i) ≫ (l.component i).iso.hom)

include he in
private theorem exists_locIso (i : H.Index) :
    ∃! a : (GroupScheme.baseChange (algebraBaseMap F K)).obj (quotientAt W i).group ≅
        (quotientAt V (l.index i)).group,
      (GroupScheme.baseChange (algebraBaseMap F K)).map (quotientAt W i).map ≫ a.hom =
        (l.component i).iso.hom ≫ (quotientAt V (l.index i)).map := by
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let : IsAffineHom (B.obj (H.component i).G).X.hom :=
    MorphismProperty.pullback_snd _ b (H.component i).reductive.isAffineHom
  let : IsAffineHom (B.obj (quotientAt W i).group).X.hom :=
    MorphismProperty.pullback_snd _ b (quotientAt W i).central.target.isAffineHom
  let := (quotientAt V (l.index i)).central.target.isAffineHom
  exact exists_quotientIso (quotient_baseChange b (quotientAt W i).central.quotient)
    (quotientAt V (l.index i)).central.quotient (l.component i).iso e (he i).symm

/-- Descend the local comparison of the groups, keeping the comparison of covers. -/
def locComponent (i : H.Index) :
    ComponentLocalization (quotientAt W i).component (quotientAt V (l.index i)).component where
  iso := (exists_locIso W V l e he i).exists.choose
  isoSC := (l.component i).isoSC
  lift := by
    have ha := (exists_locIso W V l e he i).exists.choose_spec
    rw [ComponentQuotient.lift, ComponentQuotient.lift, ← Category.assoc (H.component i).π,
      Functor.map_comp, Category.assoc, ha, ← Category.assoc (J.component (l.index i)).π,
      ← Category.assoc, (l.component i).lift, Category.assoc]

theorem locComponent_map (i : H.Index) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map (quotientAt W i).map ≫
        (locComponent W V l e he i).iso.hom =
      (l.component i).iso.hom ≫ (quotientAt V (l.index i)).map :=
  (exists_locIso W V l e he i).exists.choose_spec

theorem forget_map (i : H.Index) {T : Over (Spec (CommRingCat.of K))}
    (x : T ⟶ (J.component (l.index i)).G.X) :
    (locComponent W V l e he i).forget (x ≫ (quotientAt V (l.index i)).map.hom.hom) =
      (l.component i).forget x ≫ (quotientAt W i).map.hom.hom := by
  have hi : (quotientAt V (l.index i)).map ≫ (locComponent W V l e he i).iso.inv =
      (l.component i).iso.inv ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map
        (quotientAt W i).map := by
    apply (cancel_mono (locComponent W V l e he i).iso.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, locComponent_map,
      Iso.inv_hom_id_assoc]
  unfold ComponentLocalization.forget
  rw [Category.assoc, ← Grp.comp_hom_hom, hi, Grp.comp_hom_hom, ← Category.assoc]
  exact baseChangePointsEquiv_comp (algebraBaseMap F K) (quotientAt W i).map T _

private theorem forget_naturality {C : Component F} {D : Component K}
    (p : ComponentLocalization C D) {T U : Over (Spec (CommRingCat.of K))} (b : U ⟶ T)
    (x : T ⟶ D.G.X) :
    (Over.map (algebraBaseMap F K)).map b ≫ p.forget x = p.forget (b ≫ x) := by
  unfold ComponentLocalization.forget
  rw [Category.assoc]
  exact (baseChangePointsEquiv_naturality _ _ b _).symm

omit [CharZero F] [CharZero K] in
private theorem test_naturality (c : ClosureMap F K) {T U : Over (Spec (CommRingCat.of K))}
    (b : U ⟶ T) (a : T ⟶ barSpec K) :
    (Over.map (algebraBaseMap F K)).map b ≫ c.test a = c.test (b ≫ a) := by
  rw [ClosureMap.test, ClosureMap.test, Functor.map_comp, Category.assoc]

set_option maxHeartbeats 800000 in
/-- Localization on the two quotient families, with the original index map
and the original map of algebraic closures. -/
def localization : Localization (multiple W) (multiple V) where
  closure := l.closure
  index := l.index
  component := locComponent W V l e he
  compatible := by
    obtain ⟨f, hf, g, hg, hψ, hu⟩ := l.compatible
    refine ⟨frame W hf, frame_mem W hf, frame V hg, frame_mem V hg, ?_, hu⟩
    intro i j T a x
    change T ⟶ (quotientAt V (l.index j)).group.X at x
    change (locComponent W V l e he i).forget
        ((iso V hg (l.index i) (l.index j)).toFun a x) =
      (iso W hf i j).toFun (l.closure.test a) ((locComponent W V l e he j).forget x)
    obtain ⟨U, b, hb, y, hy⟩ := exists_epi_lift (quotientAt V (l.index j)).central.quotient x
    apply (cancel_epi ((Over.map (algebraBaseMap F K)).map b)).mp
    rw [forget_naturality, ← LocalGroupIso.naturality, ← LocalGroupIso.naturality,
      test_naturality, forget_naturality, hy, iso_map, forget_map, forget_map, iso_map, hψ]

end Fields

open Global

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    (W : GlobalCentralTorus H)

/-- The local K-family of the global quotient at a place. -/
def localFamily (v : Place F) : LocalKGroup (AtPlace F v) :=
  family (G := H.localGroup v) (W.localTorus v)

/-- Localization using the identification of the central tori at the place. -/
def localizationAt (v : Place F) :
    Localization (multiple W.toCentralTorus) (localFamily W v).toMultipleGroup :=
  localization W.toCentralTorus (W.localTorus v) (H.localization v) (W.identify v) (W.localizes v)

theorem localizationAt_map (v : Place F) (i : H.Index) :
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
        (quotientAt W.toCentralTorus i).map ≫ ((localizationAt W v).component i).iso.hom =
    ((H.localization v).component i).iso.hom ≫
        (quotientAt (W.localTorus v) ((H.localization v).index i)).map :=
  locComponent_map W.toCentralTorus (W.localTorus v) (H.localization v)
    (W.identify v) (W.localizes v) i

end Langlands.Stabilization.Geometric.Descent.QuotientFrame
