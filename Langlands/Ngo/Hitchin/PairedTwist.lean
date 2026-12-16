import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.Ngo.Hitchin.Cameral

/-! # Twists and bases for paired groups

Ngô, §4.18. Transport an equivariant isomorphism to the twisted schemes,
their spaces of sections and the cameral covers of corresponding parameters.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

namespace Dilation.Equivariant

variable {Y : Scheme.{u}} {C C' C'' Z : Over Y} {δ : Dilation C} {δ' : Dilation C'}
  {δ'' : Dilation C''} {D : LineBundle Y} {φ : C ⟶ C'}

/-- The map on twists acts in all coordinates, even on a test with no global frame. -/
theorem points_map (h : δ.Equivariant δ' φ) (T : LineTwist δ D) (T' : LineTwist δ' D)
    (x : Z ⟶ T.bundle) :
    T'.points Z (x ≫ h.map T T') = h.mapPoint (T.points Z x) := by
  rw [T'.points_natural, map, Equiv.apply_symm_apply]
  have he := T.points_natural x (𝟙 T.bundle)
  rw [Category.comp_id] at he
  rw [he]
  rfl

/-- Composites of equivariant maps are equivariant. -/
theorem comp {ψ : C' ⟶ C''} (h : δ.Equivariant δ' φ) (g : δ'.Equivariant δ'' ψ) :
    δ.Equivariant δ'' (φ ≫ ψ) := by
  intro Z r x
  rw [← Category.assoc, h, g, Category.assoc]

/-- Twisting preserves composition. -/
theorem map_comp {ψ : C' ⟶ C''} (h : δ.Equivariant δ' φ) (g : δ'.Equivariant δ'' ψ)
    (T : LineTwist δ D) (T' : LineTwist δ' D) (T'' : LineTwist δ'' D) :
    h.map T T' ≫ g.map T' T'' = map (h.comp g) T T'' := by
  apply (T''.points T.bundle).injective
  rw [g.points_map]
  unfold map
  simp only [Equiv.apply_symm_apply]
  apply TwistedPoint.ext
  funext W a e
  exact Category.assoc _ _ _

/-- A commuting square of equivariant morphisms remains commutative after twisting. -/
theorem map_square {U : Over Y} {ε : Dilation U} {ψ : C' ⟶ C''} {p : C ⟶ U} {q : U ⟶ C''}
    (h : δ.Equivariant δ' φ) (g : δ'.Equivariant δ'' ψ)
    (hp : δ.Equivariant ε p) (hq : ε.Equivariant δ'' q) (w : φ ≫ ψ = p ≫ q)
    (T : LineTwist δ D) (T' : LineTwist δ' D) (V : LineTwist ε D) (T'' : LineTwist δ'' D) :
    h.map T T' ≫ g.map T' T'' = hp.map T V ≫ hq.map V T'' := by
  apply (T''.points T.bundle).injective
  rw [g.points_map, hq.points_map]
  unfold map
  simp only [Equiv.apply_symm_apply]
  apply TwistedPoint.ext
  funext W a e
  simp only [mapPoint, Category.assoc, w]

variable {i : C ≅ C'}

theorem inverse (h : δ.Equivariant δ' i.hom) : δ'.Equivariant δ i.inv := by
  intro Z r x
  apply (cancel_mono i.hom).mp
  rw [Category.assoc, i.inv_hom_id, Category.comp_id, h, Category.assoc, i.inv_hom_id,
    Category.comp_id]

private theorem map_inverse (h : δ.Equivariant δ' i.hom) (T : LineTwist δ D)
    (T' : LineTwist δ' D) : h.map T T' ≫ map (inverse h) T' T = 𝟙 T.bundle := by
  apply (T.points T.bundle).injective
  have g : δ'.Equivariant δ i.inv := inverse h
  rw [g.points_map]
  unfold map
  simp only [Equiv.apply_symm_apply]
  apply TwistedPoint.ext
  funext W a e
  simp [mapPoint]

/-- An isomorphism of scalar twists induced by an equivariant isomorphism. -/
def mapIso (h : δ.Equivariant δ' i.hom) (T : LineTwist δ D) (T' : LineTwist δ' D) :
    T.bundle ≅ T'.bundle where
  hom := h.map T T'
  inv := map (inverse h) T' T
  hom_inv_id := h.map_inverse T T'
  inv_hom_id := map_inverse (i := i.symm) h.inverse T' T

end Dilation.Equivariant

variable {B : Scheme.{u}} (X : Over B) {C C' T T' : Over X.left} {A A' S : Over B}

/-- The natural identification of section functors induced by paired coefficients. -/
def baseIso (i : C ≅ C') : base X C ≅ base X C' :=
  Functor.isoWhiskerLeft (Over.pullback X.hom).op ((schemeYoneda X.left).mapIso i)

/-- Apply the comparison of section functors to paired scalar twists. -/
def pairedBaseIso {δ : Dilation C} {δ' : Dilation C'} {i : C ≅ C'}
    (h : δ.Equivariant δ' i.hom) (D : LineBundle X.left) :
    base X (twistedBundle δ D) ≅ base X (twistedBundle δ' D) :=
  baseIso X (h.mapIso (scalarTwist δ D) (scalarTwist δ' D))

variable (i : C ≅ C') (e : (schemeYoneda B).obj A ≅ base X C)
  (e' : (schemeYoneda B).obj A' ≅ base X C')

/-- The induced isomorphism between representing schemes of sections. -/
def representedBaseIso : A ≅ A' :=
  (schemeYoneda B).preimageIso (e ≪≫ baseIso X i ≪≫ e'.symm)

/-- Universal sections correspond under the isomorphism of bases. -/
theorem evaluation_representedBaseIso :
    (Over.pullback X.hom).map (representedBaseIso X i e e').hom ≫ evaluation X e' =
      evaluation X e ≫ i.hom := by
  have eq : (schemeYoneda B).map (representedBaseIso X i e e').hom =
      (e ≪≫ baseIso X i ≪≫ e'.symm).hom := by simp [representedBaseIso]
  have ha := types_congr_hom (NatTrans.congr_app eq (op A)) (ULift.up (𝟙 A))
  change ULift.up (𝟙 A ≫ (representedBaseIso X i e e').hom) =
    e'.inv.app (op A) (ULift.up (evaluation X e ≫ i.hom)) at ha
  rw [Category.id_comp] at ha
  rw [show (representedBaseIso X i e e').hom = classify X e' (evaluation X e ≫ i.hom) from
    congrArg ULift.down ha, evaluation_classify]

/-- The cameral covers of paired parameters agree over the same family of curves. -/
def pairedCameralIso {π : T ⟶ C} {π' : T' ⟶ C'} (j : T ≅ T')
    (w : π ≫ i.hom = j.hom ≫ π') (a : Parameter X C S) :
    cameralCover X π a ≅ cameralCover X π' (a ≫ i.hom) := by
  letI : IsIso j.hom.left := (Over.forget X.left).map_isIso j.hom
  letI : IsIso i.hom.left := (Over.forget X.left).map_isIso i.hom
  have hw : π.left ≫ i.hom.left = j.hom.left ≫ π'.left :=
    congrArg (fun f : T ⟶ C' => f.left) w
  have ha : a.left ≫ i.hom.left = 𝟙 _ ≫ (a ≫ i.hom).left := by simp
  let f := pullback.map π.left a.left π'.left (a ≫ i.hom).left
    j.hom.left (𝟙 _) i.hom.left hw ha
  letI : IsIso f := pullback.map_isIso _ _ _ _ _ _ _ hw ha
  let l := asIso f
  exact Over.isoMk l (by simp [l, f, cameralCover, pullback.map])

/-- The cameral comparison lifts the comparison of toral bundles. -/
theorem pairedCameralIso_lift {π : T ⟶ C} {π' : T' ⟶ C'} (j : T ≅ T')
    (w : π ≫ i.hom = j.hom ≫ π') (a : Parameter X C S) :
    (pairedCameralIso X i j w a).hom.left ≫ cameralLift X π' (a ≫ i.hom) =
      cameralLift X π a ≫ j.hom.left := by
  exact pullback.lift_fst _ _ _

/-- The cameral comparison for paired scalar actions, starting with a commuting
square on the untwisted schemes. -/
def pairedTwistedCameralIso {π : T ⟶ C} {π' : T' ⟶ C'} (j : T ≅ T')
    {δ : Dilation C} {δ' : Dilation C'} {ε : Dilation T} {ε' : Dilation T'}
    (h : δ.Equivariant δ' i.hom) (g : ε.Equivariant ε' j.hom)
    (p : ε.Equivariant δ π) (p' : ε'.Equivariant δ' π')
    (w : π ≫ i.hom = j.hom ≫ π') (D : LineBundle X.left)
    (a : Parameter X (twistedBundle δ D) S) :
    cameralCover X (twistedMap p D) a ≅ cameralCover X (twistedMap p' D) (a ≫ twistedMap h D) :=
  pairedCameralIso X (h.mapIso (scalarTwist δ D) (scalarTwist δ' D))
    (π := twistedMap p D) (π' := twistedMap p' D)
    (g.mapIso (scalarTwist ε D) (scalarTwist ε' D))
    (p.map_square h g p' w (scalarTwist ε D) (scalarTwist δ D)
      (scalarTwist ε' D) (scalarTwist δ' D)) a

end Langlands.Ngo.Hitchin
