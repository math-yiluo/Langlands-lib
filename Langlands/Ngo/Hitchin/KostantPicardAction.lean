import Langlands.Ngo.Hitchin.GeometricPicardAction
import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.LineGerbeProof
import Langlands.Ngo.Endoscopy.FormProof

/-! # The full line-twisted centralizer and its action for a pinned form -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
open Hitchin

/-- Connectedness at a regular mark, obtained from a chart on the full group. -/
theorem Hitchin.RegularTorusChart.marked_connected
    {B : Scheme.{u}} {X : Over B} {T C : Over X.left}
    {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J : CommGroupScheme C.left}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Surjective (π.left ∣_ rs)] [Surjective P.hom] (L : RegularTorusChart rs π P J M)
    {A : Over B} (a : Parameter X C A) (x : A ⟶ X) (hx : regularAt X rs a x = ⊤) :
    GeometricallyConnected (markedGroup X J a x).X.hom := by
  let i := IsOpenImmersion.lift rs.ι (mark X x ≫ a.left) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change y ∈ regularAt X rs a x
    rw [hx]
    trivial)
  have hi : i ≫ rs.ι = mark X x ≫ a.left := IsOpenImmersion.lift_fac _ _ _
  have sq := (IsPullback.of_hasPullback (pullback.snd J.X.hom a.left) (mark X x)).paste_horiz
    (IsPullback.of_hasPullback J.X.hom a.left)
  rw [← hi] at sq
  exact MorphismProperty.of_isPullback
    (sq.of_right' (isPullback_morphismRestrict J.X.hom rs).flip) L.geometricallyConnected

namespace ToralTwist.KostantPair.Centralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {Θ : Type v} [Group Θ]
  {ρ : EtaleRightTorsor S Θ} {α : Θ →* P.Aut} {A : ToralTwist f ρ α}
  {β : Θ →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {sectionMap : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ sectionMap}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (D : LineBundle S)

/-- The regular centralizer with both the outer and line bundle twists. -/
abbrev lineGroup : CommGroupScheme (H.base.twistedBase D).left :=
  letI := H.comm
  (StabilizerEvaluation.groupDilation H.scaling_spec).commGroup
    (scalarTwist (.ofGm H.scaling) D) (scalarTwist (.ofGm H.base.baseAction) D)

theorem lineGroup_affine : IsAffineHom (H.lineGroup D).X.hom := by
  have := H.affine
  exact inferInstanceAs (IsAffineHom ((StabilizerEvaluation.groupDilation H.scaling_spec).group
    (scalarTwist (.ofGm H.scaling) D) (scalarTwist (.ofGm H.base.baseAction) D)).X.hom)

theorem lineGroup_smooth : Smooth (H.lineGroup D).X.hom := by
  have := H.smooth
  exact inferInstanceAs (Smooth ((StabilizerEvaluation.groupDilation H.scaling_spec).group
    (scalarTwist (.ofGm H.scaling) D) (scalarTwist (.ofGm H.base.baseAction) D)).X.hom)

/-- For the pinned data, evaluation is an isomorphism onto the stabilizer
on the line-twisted regular open. -/
theorem lineEvaluation_regular : (H.lineEvaluation hg D).IsRegularOn
    ((scalarTwist (.ofGm H.lie.action) D).twistOpen K.regular) :=
  (lineGerbe H hg D).band

local notation "X₀" => Over.mk f
local notation "C₀" => ToralTwist.Dilation.twistedBase (Centralizer.base H) D
local notation "J₀" => lineGroup H D

variable {Z : Over (Spec (CommRingCat.of k))}
  (a : Parameter (Over.mk f) (H.base.twistedBase D) Z)

/-- The full Higgs fibre of the line-twisted adjoint representation. -/
abbrev lineHiggsFiber : Type (u + 1) :=
  let Q := K.squareAction hg H.base H.lie
  let L := scalarTwist Q.space D
  let T := scalarTwist Q.base D
  letI := Hitchin.Dilation.Commutes.action Q.commutes L
  HiggsFiber (G := B.bundle) (V := L.bundle) (C := C₀) X₀ a (Hitchin.Dilation.Equivariant.map Q.equivariant L T)
    (Q.invariant_twist L T)

/-- The action on arbitrary parameter groupoids using the comparison with stabilizers. -/
def linePicardAction :
    Picard X₀ J₀ a × H.lineHiggsFiber hg D a ⥤ H.lineHiggsFiber hg D a := by
  let Q := K.squareAction hg H.base H.lie
  let L := scalarTwist Q.space D
  let T := scalarTwist Q.base D
  letI := Hitchin.Dilation.Commutes.action Q.commutes L
  have : IsAffineHom B.bundle.X.hom :=
    (B.isReductive (p.isConnectedReductive.isReductive.baseChange f)).isAffineHom
  have : IsAffineHom (J₀).X.hom := H.lineGroup_affine D
  exact picardAction (X := X₀) (G := B.bundle) (J := J₀) (H.lineEvaluation hg D) a
    (Q.invariant_twist L T)

variable {Ω : Type u} [Field Ω]
  (s : Spec (CommRingCat.of Ω) ⟶ Z.left)
local notation "t" => Over.mk s
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "c" => testParameter (C := C₀) (A := Z) X₀ a t

/-- The action on a field fibre of the family, with acting objects
in the unframed Picard stack over the test field. -/
def lineGeometricAction :
    (testPicardStack (C := C₀) (A := Z) X₀ J₀ a t).obj (.mk (op pt)) × H.lineHiggsFiber hg D c ⥤
      H.lineHiggsFiber hg D c := by
  let Q := K.squareAction hg H.base H.lie
  let L := scalarTwist Q.space D
  let T := scalarTwist Q.base D
  letI := Hitchin.Dilation.Commutes.action Q.commutes L
  have : IsAffineHom B.bundle.X.hom :=
    (B.isReductive (p.isConnectedReductive.isReductive.baseChange f)).isAffineHom
  have : IsAffineHom (J₀).X.hom := H.lineGroup_affine D
  exact geometricPicardAction (X := X₀) (G := B.bundle) (J := J₀) (C := C₀) (A := Z) a s (H.lineEvaluation hg D) (Q.invariant_twist L T)

local notation "rs₀" => ToralTwist.Dilation.twistedRegular (Centralizer.base H) D
local notation "π₀" => ToralTwist.Dilation.twistedCover (Centralizer.base H) D

/-- Components for a represented framed family with regular mark. The chart
and atlas are separate inputs on the full group. -/
theorem lineStackComponents [Module.Free ℤ M] [Module.Finite ℤ M]
    {P₀ : Over S} [Surjective P₀.hom] [Surjective ((π₀).left ∣_ rs₀)]
    (L : RegularTorusChart (X := X₀) (C := C₀) (T := H.base.twistedSpace D) rs₀ π₀ P₀ J₀ M)
    (x : Z ⟶ X₀) (hx : regularAt X₀ rs₀ a x = ⊤)
    (R : RigidifiedRepresentation X₀ J₀ a x) [IsAlgClosed Ω]
    (h : HasLocallyFiniteTypeSmoothSchemeAtlas (testPicardStack X₀ J₀ a t)) :
    let Y := testCurve X₀ Z t
    let J := testCentralizer X₀ J₀ a t
    ∃ e : _root_.ConnectedComponents (pullback s R.group.X.hom : Scheme) ≃
          pointComponents (picardIsoClasses Y J),
      ∀ F : rigidifiedFiber X₀ J₀ a x t, e (R.component F) =
        picardPointComponentsEquiv Y J h (picardClass Y J F.torsor) := by
  have : Smooth (J₀).X.hom := H.lineGroup_smooth D
  have : GeometricallyConnected (markedGroup X₀ J₀ a x).X.hom := L.marked_connected a x hx
  exact R.stackComponents s h

/-- Specialize to a field point of the generically regular open. The map `b`
may in particular be the composite through a pointed chart. -/
abbrev regularGeometricAction [Smooth (Over.mk f).hom]
    (b : Spec (CommRingCat.of Ω) ⟶ (regularBase X₀ rs₀ a).left) :=
  H.lineGeometricAction hg D (regularParameter X₀ rs₀ a) b

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
