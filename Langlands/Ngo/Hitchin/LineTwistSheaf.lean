import Langlands.Ngo.Hitchin.LineTwistChart
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationZariski

/-! # Descent for the scalar twist

Glue the coordinate of a twisted point in each frame on the corresponding
pullback of the covering sieve. Separatedness enforces both compatibilities.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C Z W : Over Y} {D : LineBundle Y} {δ : Dilation C}

namespace TwistedPoint

variable {J : GrothendieckTopology (Over Y)} [J.Subcanonical] {S : Sieve Z}
  (s : Presieve.FamilyOfElements (lineTwistFunctor δ D) S.arrows)
  (hs : s.Compatible) (hS : S ∈ J Z)

/-- Read a matching family in a frame over a test `a`, on the pullback sieve. -/
def matching (a : W ⟶ Z) (e : LineFrame D W) :
    Presieve.FamilyOfElements (yoneda.obj C) (S.pullback a).arrows :=
  fun _ f hf => (s (f ≫ a) hf).coord (𝟙 _) (e.restrict f)

private theorem family_congr {a b : W ⟶ Z} {ha : S a} {hb : S b} (e : a = b) :
    s a ha = s b hb := by subst b; rfl

include hs in
theorem compatible (a : W ⟶ Z) (e : LineFrame D W) : (matching s a e).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).mpr
  intro U V f g hf
  let z := s (f ≫ a) hf
  change (s ((g ≫ f) ≫ a) _).coord _ _ = g ≫ z.coord (𝟙 _) (e.restrict f)
  rw [z.naturality, Category.comp_id, LineFrame.restrict_comp]
  have hh : S ((g ≫ f) ≫ a) := (S.pullback a).downward_closed hf g
  have he : s ((g ≫ f) ≫ a) hh = z.restrict g := by
    exact (family_congr s (Category.assoc g f a)).trans (hs.to_sieveCompatible (f ≫ a) g hf)
  rw [he]
  change z.coord (𝟙 _ ≫ g) _ = _
  rw [Category.id_comp]

include hS in
private theorem sheafFor (a : W ⟶ Z) : Presieve.IsSheafFor (yoneda.obj C) (S.pullback a).arrows :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj C) _
    (J.pullback_stable a hS)

/-- The unique coordinate on the test extending the matching family in this frame. -/
def glueCoord (a : W ⟶ Z) (e : LineFrame D W) : W ⟶ C :=
  (sheafFor hS a).amalgamate (matching s a e) (compatible s hs a e)

theorem glueCoord_spec (a : W ⟶ Z) (e : LineFrame D W) {V : Over Y} (f : V ⟶ W)
    (hf : S (f ≫ a)) :
    f ≫ glueCoord s hs hS a e = (s (f ≫ a) hf).coord (𝟙 _) (e.restrict f) :=
  (sheafFor hS a).valid_glue (compatible s hs a e) f hf

/-- Glue the coordinates on all framed tests to one twisted point. -/
def glue : TwistedPoint δ D Z where
  coord a e := glueCoord s hs hS a e
  naturality a e f := by
    apply (sheafFor (C := C) hS (f ≫ a)).isSeparatedFor.ext
    intro V g hg
    change g ≫ f ≫ glueCoord s hs hS a e = g ≫ glueCoord s hs hS (f ≫ a) (e.restrict f)
    rw [← Category.assoc, glueCoord_spec s hs hS _ _ _ (show S ((g ≫ f) ≫ a) by
      rw [Category.assoc]; exact hg), glueCoord_spec s hs hS _ _ _ hg,
      LineFrame.restrict_comp]
    exact congrArg (fun z : TwistedPoint δ D V => z.coord (𝟙 V) (e.restrict (g ≫ f)))
      (family_congr s (hb := hg) (Category.assoc g f a))
  changeFrame a e e' := by
    apply (sheafFor (C := C) hS a).isSeparatedFor.ext
    intro V f hf
    change f ≫ glueCoord s hs hS a e' = f ≫ δ.act _ (glueCoord s hs hS a e)
    rw [δ.naturality, glueCoord_spec s hs hS _ _ _ hf, glueCoord_spec s hs hS _ _ _ hf,
      ← LineFrame.ratio_restrict]
    exact (s (f ≫ a) hf).changeFrame _ _ _

theorem glueCoord_mem (a : W ⟶ Z) (e : LineFrame D W) (ha : S a) :
    glueCoord s hs hS a e = (s a ha).coord (𝟙 _) e := by
  have he := glueCoord_spec s hs hS a e (𝟙 _) (by simpa using ha)
  rw [Category.id_comp, LineFrame.restrict_id,
    family_congr s (hb := ha) (Category.id_comp a)] at he
  exact he

theorem glue_spec : s.IsAmalgamation (glue s hs hS) := by
  intro W a ha
  apply TwistedPoint.ext
  funext V g e
  change glueCoord s hs hS (g ≫ a) e = (s a ha).coord g e
  rw [glueCoord_mem s hs hS _ _ (S.downward_closed ha g), hs.to_sieveCompatible a g ha]
  change (s a ha).coord (𝟙 _ ≫ g) _ = _
  rw [Category.id_comp]

theorem glue_unique (z : TwistedPoint δ D Z) (hz : s.IsAmalgamation z) : z = glue s hs hS := by
  apply TwistedPoint.ext
  funext W a e
  apply (sheafFor (C := C) hS a).isSeparatedFor.ext
  intro V f hf
  change f ≫ z.coord a e = f ≫ glueCoord s hs hS a e
  rw [z.naturality, glueCoord_spec s hs hS _ _ _ hf, ← hz (f ≫ a) hf]
  change _ = z.coord (𝟙 _ ≫ f ≫ a) _
  rw [Category.id_comp]

end TwistedPoint

/-- Descent holds for any subcanonical topology on the slice. -/
theorem lineTwist_isSheaf (δ : Dilation C) (D : LineBundle Y)
    (J : GrothendieckTopology (Over Y)) [J.Subcanonical] :
    CategoryTheory.Presheaf.IsSheaf J (lineTwistFunctor δ D) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro Z S hS s hs
  exact ⟨TwistedPoint.glue s hs hS, TwistedPoint.glue_spec s hs hS,
    TwistedPoint.glue_unique s hs hS⟩

/-- The fppf sheaf of the scalar twist. -/
def lineTwistSheaf (δ : Dilation C) (D : LineBundle Y) : FppfSheaf Y :=
  ⟨lineTwistFunctor δ D, lineTwist_isSheaf δ D _⟩

/-- The chosen frame neighborhoods as an open cover of the base. -/
abbrev lineFrameCover (D : LineBundle Y) : Y.OpenCover where
  I₀ := Y
  X y := (D.trivializingOpen y).toScheme
  f y := (D.trivializingOpen y).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun y => ⟨y, ⟨y, D.mem_trivializingOpen y⟩, rfl⟩, fun _ => inferInstance⟩

/-- A scheme model of the scalar twist, obtained by gluing along the frame cover. -/
def scalarTwist (δ : Dilation C) (D : LineBundle Y) : LineTwist δ D :=
  let h := LocalRepresentation.exists_representation_zariski (lineTwist_isSheaf δ D _)
    (lineFrameCover D) (fun y => (Over.pullback (D.trivializingOpen y).ι).obj C)
    (fun y => lineTwistLocalRepresentation δ (localFrame D y))
  ⟨h.choose, h.choose_spec.some⟩

/-- The associated scheme over the original base. -/
abbrev twistedBundle (δ : Dilation C) (D : LineBundle Y) : Over Y :=
  coefficient (scalarTwist δ) D

/-- The induced morphism on the chosen models for the scalar twists. -/
def twistedMap {C' : Over Y} {δ' : Dilation C'} {φ : C ⟶ C'}
    (h : δ.Equivariant δ' φ) (D : LineBundle Y) : twistedBundle δ D ⟶ twistedBundle δ' D :=
  h.map (scalarTwist δ D) (scalarTwist δ' D)

end Langlands.Ngo.Hitchin
