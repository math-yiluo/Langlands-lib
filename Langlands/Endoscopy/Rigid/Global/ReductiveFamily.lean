import Langlands.Endoscopy.Rigid.Global.ReductiveSum
import Langlands.Endoscopy.Rigid.Global.TorusFamily
import Langlands.Endoscopy.Rigid.Global.NormMap
import Langlands.Endoscopy.Rigid.ReductiveIsomorphismExistenceProof
import Langlands.Endoscopy.Rigid.ReductiveIsomorphismUniquenessProof

/-! # The reductive family in global rigid duality

The local vertical arrows are the bijections of Kaletha's local Theorem 4.11.
The global family and its compatibility conditions describe the left square
of Theorem 3.8.1 of *Global rigid inner forms*.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open _root_.CategoryTheory.Limits
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ιF) {W : LocalExtensions F} (hW : W.IsCanonical) (v : Place F)

/-- Local duality extending the normalized torus bijections at a completion. -/
def localReductiveFamily : Rigid.ReductiveFamily (W v) :=
  (reductiveIsomorphismExistence _ _ _ (isLocalInvariant_placeInvariant v) _ (hW v)
    _ (localTorusFamily_spec hW v)).choose

theorem localReductiveFamily_spec :
    IsKalethaReductiveFamily (W v) (localTorusFamily hW v) (localReductiveFamily hW v) :=
  (reductiveIsomorphismExistence _ _ _ (isLocalInvariant_placeInvariant v) _ (hW v)
    _ (localTorusFamily_spec hW v)).choose_spec

theorem localReductiveFamily_eq {j : Rigid.ReductiveFamily (W v)}
    (hj : IsKalethaReductiveFamily (W v) (localTorusFamily hW v) j) :
    localReductiveFamily hW v = j := by
  funext X hX
  apply Equiv.ext
  exact reductiveIsomorphismUniqueness _ _ _ (isLocalInvariant_placeInvariant v) _ (hW v)
    _ (localTorusFamily_spec hW v) _ _ (localReductiveFamily_spec hW v) hj X hX

/-- The local simply connected quotient for a completed pair. -/
abbrev LocalH1sc (W : LocalExtensions F) (X : ReductiveObject F) (v : Place F) :=
  AbelianizedH1 (W v) (completedReductivePair X v).z
    ((completedReductivePair X v).π ≫ (completedReductivePair X v).d)

/-- The image of the trivial local cocycle in the simply connected quotient. -/
def localBasepoint (W : LocalExtensions F) (X : ReductiveObject F) (v : Place F) :
    LocalH1sc W X v :=
  AbelianizedH1.mk (W v) _ _ (Rigid.RigidH1.mk (W v) (trivialRigidCocycle (W v) _ _))

/-- The vertical arrow at a place, on the actual completed pair. -/
def localReductiveEquiv {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) :
    LocalReductiveLattice h v ≃ LocalH1sc W X v :=
  localReductiveFamily hW v (completedReductivePair X v) (completedReductivePair_valid X v h)

theorem localReductiveEquiv_zero {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) :
    localReductiveEquiv hW v h 0 = localBasepoint W X v :=
  PairingKernel.iota_zero (localReductiveFamily_spec hW v) _ _

/-- The global vertical bijections for all reductive pairs. -/
abbrev ReductiveFamily := ∀ (X : ReductiveObject F) (h : X.IsValid (AlgebraicClosure F)),
  ReductivePlusTor ιF h ≃ H1sc E X.z (X.π ≫ X.d)

variable {E} (I : ReductiveFamily E)

/-- Naturality evaluated on representatives of the simply connected quotient. -/
def ReductiveFamily.Natural : Prop :=
  ∀ (X Y : ReductiveObject F) (hX : X.IsValid (AlgebraicClosure F))
    (hY : Y.IsValid (AlgebraicClosure F)) (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q)
    (y : ReductivePlusTor ιF hX) (x : SchemeRigidH1 X.z E), H1sc.mk E X.z (X.π ≫ X.d) x = I X hX y →
      H1sc.mk E Y.z (Y.π ≫ Y.d) (schemeMap E X.z Y.z f g hz x) =
        I Y hY (reductivePlusMap ιF hX hY f b sq y)

/-- Compatibility with morphisms from torus pairs. -/
def ReductiveFamily.ExtendsTorus {B : Tower F} (hB : B.Admissible ιF) (T : TorusFamily E) : Prop :=
  ∀ (A : TorusObject F) (hA : IsTorusPair A) (X : ReductiveObject F)
    (hX : X.IsValid (AlgebraicClosure F)) (f : A.S.toGrp ⟶ X.G) (b : A.Sbar.toGrp ⟶ X.Gbar)
    (g : A.Z ⟶ X.Z) (hz : A.z ≫ f = g ≫ X.z) (sq : CommGroupScheme.groupHom A.q ≫ b = f ≫ X.q)
    (y : TorusPlusTor ιF A.q),
    H1sc.mk E X.z (X.π ≫ X.d) (schemeMap E A.z X.z f g hz (T A hA y).toMul) =
      I X hX (torusToReductivePlus ιF hX hB hA.global f b sq y)

/-- The square for each compatible choice of maximal tori and localizing map. -/
def ReductiveFamily.Localizes : Prop :=
  ∀ (W : LocalExtensions F) (hW : W.IsCanonical) (v : Place F) (L : LocalizingMap v E (W v))
    (X : ReductiveObject F) (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)
    (y : ReductivePlusTor ιF h),
    reductiveLocalization X h L (I X h y) =
      localReductiveEquiv hW v h (reductiveLatticeLocalization ιF h a v y)

namespace ReductiveFamily

variable {I} {X Y : ReductiveObject F} (hX : X.IsValid (AlgebraicClosure F))
  (hY : Y.IsValid (AlgebraicClosure F))

/-- Transport along the lattice map. Naturality identifies this map with
pushforward of classes for every compatible map of central subgroups. -/
def push (I : ReductiveFamily E) (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar)
    (sq : X.q ≫ b = f ≫ Y.q) (x : H1sc E X.z (X.π ≫ X.d)) : H1sc E Y.z (Y.π ≫ Y.d) :=
  I Y hY (reductivePlusMap ιF hX hY f b sq ((I X hX).symm x))

theorem push_mk (hi : I.Natural) (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q) (x : SchemeRigidH1 X.z E) :
    push hX hY I f b sq (H1sc.mk E X.z (X.π ≫ X.d) x) =
      H1sc.mk E Y.z (Y.π ≫ Y.d) (schemeMap E X.z Y.z f g hz x) :=
  (hi X Y hX hY f b g hz sq _ x ((I X hX).apply_symm_apply _).symm).symm

theorem apply_zero (hi : I.Natural) : I X hX 0 = H1sc.mk E X.z (X.π ≫ X.d) 1 := by
  obtain ⟨x, hx⟩ := H1sc.mk_surjective E X.z (X.π ≫ X.d) (I X hX 0)
  have hz : X.z ≫ (0 : X.G ⟶ X.G) = (0 : X.Z ⟶ X.Z) ≫ X.z := by rw [comp_zero, zero_comp]
  have sq : X.q ≫ (0 : X.Gbar ⟶ X.Gbar) = (0 : X.G ⟶ X.G) ≫ X.q := by rw [comp_zero, zero_comp]
  have e := hi X X hX hX 0 0 0 hz sq 0 x hx
  rw [map_zero] at e
  rw [← e]
  apply congrArg (H1sc.mk E X.z (X.π ≫ X.d))
  induction x using Quotient.inductionOn with
  | h z =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change z.val.val w ≫ (0 : X.G ⟶ X.G).hom.hom = 1
    exact MonObj.comp_one _

include hW in
theorem localization_independent (hl : I.Localizes) (L : LocalizingMap v E (W v))
    (a b : CompatibleChoices X.q) (y : ReductivePlusTor ιF hX) :
    reductiveLatticeLocalization ιF hX a v y = reductiveLatticeLocalization ιF hX b v y := by
  apply (localReductiveEquiv hW v hX).injective
  exact (hl W hW v L X hX a y).symm.trans (hl W hW v L X hX b y)

end ReductiveFamily

end Langlands.Endoscopy.Rigid.Global
