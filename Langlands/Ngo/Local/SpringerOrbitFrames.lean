import Langlands.GroupScheme.Loop.SpringerRegularOrbit
import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.Ngo.RegularOrbit

/-! # Local frames for sections in the smooth orbit -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.SmoothSectionOrbit

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z} {U : Z.left.Opens}
    {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S} (h : SmoothSectionOrbit b ε U)
    (a : Over.mk r ⟶ C)

include h

/-- All translates of the reference point on the disc land in the regular open. -/
theorem referenceRegular :
    (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).ReferenceRegular := by
  intro W g
  let z := g • (toUnit W ≫ (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).gamma)
  let t := lift (baseChangePointsEquiv r G W g) (basePoint (Z := Over.mk r) W ≫ a)
  have he : point r Z W z = t ≫ sectionOrbit b ε := by
    unfold t z
    erw [SpringerDatum.point_specialize_smul, SpringerDatum.point_specialize b (a ≫ ε) U,
      sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, Category.assoc]
  rintro _ ⟨x, rfl⟩
  change (point r Z W z).left x ∈ U
  rw [he]
  exact h.choose ⟨t.left x, rfl⟩

/-- The regular point defined by the section is natural in the coefficient algebra. -/
def regularSection [Flat ((baseChange r).obj G).X.hom]
    [LocallyOfFinitePresentation ((baseChange r).obj G).X.hom] :
    (Functor.const (CommAlgCat.{u} k)).obj PUnit ⟶
      (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).regularPart.toFunctor where
  app A := TypeCat.ofHom (fun _ => SpringerDatum.regularUnit (h.referenceRegular a) A)
  naturality {_ _} f := by
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    exact (Picard.map_unit (J := (baseChange r).obj G) f).symm

/-- Pull the orbit map back to the torsor on which the section is evaluated. -/
private theorem exists_lift {A : CommAlgCat.{u} k}
    {x : Framed ((baseChange r).obj G) A}
    (s : (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).Sections x)
    (hs : s.LiesIn (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).regular) :
    ∃ V : Over (discSpec A).left, Flat V.hom ∧ LocallyOfFinitePresentation V.hom ∧
      Surjective V.hom ∧ ∃ (v : V ⟶ x.P.X)
        (q : (Over.map r).obj ((Over.map (discSpec A).hom).obj V) ⟶ G.X ⊗ C),
        point r Z _ (SectionMap.value s.val v) = q ≫ sectionOrbit b ε := by
  let d := (discSpec A).hom
  let z := point r Z _ (SectionMap.value s.val (𝟙 x.P.X))
  have hz : Set.range z.left ⊆ U := by
    rintro _ ⟨w, rfl⟩
    change (pullback.fst Z.hom r) ((SectionMap.value s.val (𝟙 x.P.X)).left w) ∈ U
    rw [SectionMap.value_left, Over.id_left, Category.id_comp]
    exact hs w
  let φ := liftToOpen U z hz
  obtain ⟨hr, hsm, hsur⟩ := h
  let p := liftToOpen U (sectionOrbit b ε) hr
  let V := Over.mk (pullback.fst φ.left p.left ≫ x.P.X.hom)
  let v : V ⟶ x.P.X := Over.homMk (pullback.fst φ.left p.left)
  let q : (Over.map r).obj ((Over.map d).obj V) ⟶ G.X ⊗ C :=
    Over.homMk (pullback.snd φ.left p.left) (by
      rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w φ]
      change pullback.fst φ.left p.left ≫ (x.P.X.hom ≫ d) ≫ r =
        ((pullback.fst φ.left p.left ≫ x.P.X.hom) ≫ d) ≫ r
      simp only [Category.assoc])
  have he : (Over.map r).map ((Over.map d).map v) ≫ φ = q ≫ p := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  refine ⟨V, ?_, ?_, ?_, v, q, ?_⟩
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · have eq : point r Z _ (SectionMap.value s.val v) =
        (Over.map r).map ((Over.map d).map v) ≫ z := by
      apply Over.OverMorphism.ext
      change (SectionMap.value s.val v).left ≫ pullback.fst Z.hom r =
        v.left ≫ (SectionMap.value s.val (𝟙 x.P.X)).left ≫ pullback.fst Z.hom r
      rw [SectionMap.value_left, SectionMap.value_left, Over.id_left, Category.id_comp]
      exact Category.assoc _ _ _
    rw [eq, ← liftToOpen_comp U z hz, ← Category.assoc, he, Category.assoc,
      liftToOpen_comp]

omit h in
private theorem translate_frame
    {H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {D : SpringerDatum H} {A : CommAlgCat.{u} k} {x : Framed H A}
    (s : D.Sections x) {V : Over (discSpec A).left} (v : V ⟶ x.P.X)
    (g : (Over.map (discSpec A).hom).obj V ⟶ H.X)
    (hv : SectionMap.value s.val v = g • (toUnit _ ≫ D.gamma)) :
    ∃ w : V ⟶ x.P.X, s.IsReferenceFrame w := by
  let d := (discSpec A).hom
  let j := (baseChangePointsEquiv d H V).symm g⁻¹
  have hj : point d H.X V j = g⁻¹ := (baseChangePointsEquiv d H V).apply_symm_apply _
  refine ⟨j • v, ?_⟩
  unfold SpringerDatum.Sections.IsReferenceFrame
  rw [SectionMap.value_smul, hj, hv, inv_smul_smul]

/-- An invariant with separated target fixes the parameter of the orbit lift.
Translation by the inverse group element then gives a reference frame. -/
theorem localFrames [IsSeparated C.hom] (hi : b.hom ≫ χ = snd G.X Z ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) :
    (SpringerDatum.specialize (k := k) b r (a ≫ ε) U).LocalFrames := by
  intro A x s hs
  obtain ⟨V, hf, hl, hu, v, q, he⟩ := h.exists_lift a s hs
  let d := (discSpec A).hom
  let W := (Over.map d).obj V
  have : IsSeparated ((Over.pullback r).obj C).hom :=
    inferInstanceAs (IsSeparated (pullback.snd C.hom r))
  have hc : q ≫ snd G.X C = basePoint (Z := Over.mk r) W ≫ a := by
    rw [← sectionOrbit_comp_of_invariant hi hε, ← Category.assoc, ← he]
    apply (SpringerDatum.specialize_section_iff (k := k) b U χ ε hε a _).mp
    exact s.invariant (SpringerDatum.specialize_invariant (k := k) b (a ≫ ε) U hi) v
  let g := (baseChangePointsEquiv r G W).symm (q ≫ fst G.X C)
  refine ⟨V, hf, hl, hu, translate_frame s v g ?_⟩
  apply (point r Z W).injective
  rw [he, sectionOrbit, b.naturality, ← Category.assoc q (snd G.X C), hc, Category.assoc]
  erw [SpringerDatum.point_specialize_smul b (a ≫ ε) U,
    SpringerDatum.point_specialize b (a ≫ ε) U, MulEquiv.apply_symm_apply]

end Langlands.Ngo.SmoothSectionOrbit
