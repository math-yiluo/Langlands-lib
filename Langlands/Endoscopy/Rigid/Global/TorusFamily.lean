import Langlands.Endoscopy.Rigid.Global.TorusPair
import Langlands.Endoscopy.Rigid.Global.Commutative
import Langlands.Endoscopy.Rigid.Global.LocalCanonical
import Langlands.Endoscopy.Rigid.TorusIsomorphismExistence
import Langlands.Endoscopy.Rigid.TorusIsomorphismUniquenessProof

/-! # Families of isomorphisms for torus pairs

Naturality and the localization square of Kaletha, *Global rigid inner
forms*, Theorem 3.7.3, with the local isomorphisms of Kaletha 2016.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ιF) {W : LocalExtensions F} (hW : W.IsCanonical) (v : Place F)

/-- The local isomorphisms for the actual invariant at a completion. -/
def localTorusFamily : Rigid.TorusFamily (W v) :=
  (exists_isKalethaTorusFamily (isLocalInvariant_placeInvariant v) (hW v)).choose

theorem localTorusFamily_spec :
    IsKalethaTorusFamily (placeInvariant v) (W v) (localTorusFamily hW v) :=
  (exists_isKalethaTorusFamily (isLocalInvariant_placeInvariant v) (hW v)).choose_spec

theorem localTorusFamily_eq {j : Rigid.TorusFamily (W v)}
    (hj : IsKalethaTorusFamily (placeInvariant v) (W v) j) : localTorusFamily hW v = j := by
  funext X hX
  apply Equiv.ext
  exact torusIsomorphismUniquenessStatement _ _ _ (isLocalInvariant_placeInvariant v)
    _ (hW v) _ _ (localTorusFamily_spec hW v) hj X hX

/-- A family of group isomorphisms from global cocharacters to rigid classes. -/
abbrev TorusFamily := ∀ (X : TorusObject F), IsTorusPair X →
  TorusPlusTor ιF X.q ≃+ Additive (SchemeRigidH1 X.z E)

variable {E} (I : TorusFamily E)

/-- Naturality for every square of finite subgroups and tori and compatible
map of the chosen quotient tori. -/
def TorusFamily.Natural : Prop :=
  ∀ (X Y : TorusObject F) (hX : IsTorusPair X) (hY : IsTorusPair Y)
    (a : X.S ⟶ Y.S) (b : X.Sbar ⟶ Y.Sbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ CommGroupScheme.groupHom a = g ≫ Y.z) (hq : a ≫ Y.q = X.q ≫ b)
    (x : TorusPlusTor ιF X.q),
    (I Y hY (torusPlusMap ιF a b hq x)).toMul =
      schemeMap E X.z Y.z (CommGroupScheme.groupHom a) g hz (I X hX x).toMul

/-- The localization square at every place and for every canonical local
extension and compatible gerbe morphism. -/
def TorusFamily.Localizes : Prop :=
  ∀ (W : LocalExtensions F) (hW : W.IsCanonical) (v : Place F) (L : LocalizingMap v E (W v))
    (X : TorusObject F) (hX : IsTorusPair X) (x : TorusPlusTor ιF X.q),
    schemeLocalization X.z L (I X hX x).toMul =
      localTorusFamily hW v (completedPair X v) (hX.local v)
        (torusLocalization ιF v X.q hX.global.isTorus hX.global.isTorus_bar x)

variable (ιF) {X : TorusObject F} (hX : IsTorusPair X)

/-- Additive coordinates for the local rigid classes. -/
abbrev LocalTorusClasses (W : LocalExtensions F) (X : TorusObject F) (v : Place F) :=
  Additive (Rigid.SchemeRigidH1 (W v) (atCompletion v X.z))

/-- The vertical arrow at a single place including the change of lattice. -/
def localTorusEquiv : (torusCoefficients (AlgebraicClosure F) X.q).LocalTor
    ((absoluteSystem ιF).dot v) ≃+ LocalTorusClasses W X v :=
  (completionPlusEquiv ιF v X.q hX.global.isTorus hX.global.isTorus_bar).toAddEquiv.trans
    { toEquiv := (localTorusFamily hW v (completedPair X v) (hX.local v)).trans
        Additive.ofMul
      map_add' := fun x y => (localTorusFamily_spec hW v).additive _ (hX.local v) x y }

/-- The vertical arrow on the direct sums in Corollary 3.7.4. -/
def torusSumEquiv : (absoluteSystem ιF).LocalFamily (torusCoefficients (AlgebraicClosure F) X.q)
    ≃+ DirectSum (Place F) (LocalTorusClasses W X) :=
  DirectSum.congrAddEquiv fun w => localTorusEquiv ιF hW w hX

theorem torusSumEquiv_apply
    (y : (absoluteSystem ιF).LocalFamily (torusCoefficients (AlgebraicClosure F) X.q)) :
    torusSumEquiv ιF hW hX y v = localTorusEquiv ιF hW v hX (y v) := rfl

variable {ιF I}

theorem TorusFamily.Localizes.apply (hI : I.Localizes)
    (L : LocalizingMap v E (W v)) (x : TorusPlusTor ιF X.q) :
    (torusSumEquiv ιF hW hX ((absoluteSystem ιF).localizations
      (torusCoefficients (AlgebraicClosure F) X.q) x) v).toMul =
      schemeLocalization X.z L (I X hX x).toMul :=
  (hI W hW v L X hX x).symm

end Langlands.Endoscopy.Rigid.Global
