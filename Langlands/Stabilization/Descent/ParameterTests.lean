import Langlands.Stabilization.Descent.ParameterClasses
import Langlands.Stabilization.Descent.ParameterChanges
import Langlands.Stabilization.Descent.ParameterEllipticity
import Langlands.Stabilization.Descent.LevelComparison
import Langlands.Stabilization.Descent.CentralCharacter
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # Tests on the stable parameter of an ordinary prenorm -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme Global TwistedElliptic StableParameters GeometricCoefficients
open GeometricCoefficients.Input.Parameters GeometricCoefficients.CentreTest

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

/-- Use the signed orbit roots and the modified action on cocharacters. -/
def FixedCentre (M : Model A D) (Y : Cocharacters M.coords) (p : MW.Raw A D) : Set Y.Y :=
  {z | (∀ a : A.T.OrbitRoot, a.active p.mu → Y.root a z = 0) ∧
    ∀ σ, Y.weyl (value p σ) (Y.gal σ z) = z}

/-- A central point fixed after accounting for the translation of the origin. -/
def CentralPoint (m : A.T.Target) (D : TwistedInnerForm θ L) : Prop :=
  (∃ z : centre A, A.T.conorm z.val = m) ∧ ∀ σ : Gal F, σ • m = A.T.centralTwist D σ * m

variable {V : Finset (Place F)} {I : Input F V}

/-- Transport along an identification with the source in a coefficient system. -/
def reindex {B B' : Coordinates F} (e : B = B') : Stab B ≃ Stab B' :=
  Equiv.cast (congrArg Stab e)

def reindexMu {B B' : Coordinates F} (e : B = B') : B.Mu → B'.Mu :=
  cast (congrArg Coordinates.Mu e)

def reindexW {B B' : Coordinates F} (e : B = B') : B.W → B'.W :=
  cast (congrArg Coordinates.W e)

/-- Supply the actual global injection and retain the other coefficient data. -/
def withClasses (P : I.Parameters) {D : TwistedInnerForm I.X.twist L} {M : Model A D}
    {C : Comparison M} (J : ClassComparison I.X.group.reductive C) (e : M.coords = P.source) :
    I.Parameters :=
  { P with chi := J.chiDesc.trans (reindex e).toEmbedding }

/-- The unit tests at all presentations of the local Weyl orbit of a point. -/
def GoodOrbit {P : I.Parameters} (R : P.Outside) (m : P.source.Mu) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    ∀ (w : (R.target v).W) t u, (R.target v).present t u =
      (R.target v).act w ((R.restriction v).torus m) → ∀ a,
      GoodRoot v ((R.target v).norm a t).val (R.typeTwo v a ∨ (R.target v).typeThree a)

/-- (nr3) and (nr4) on the restricted point and cocycle before normalization. -/
def LevelTests {P : I.Parameters} (R : P.Outside) (B : R.Charts)
    (e : M.coords = P.source) (p : MW.Raw A D) : Prop :=
  ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    let r := R.restriction v
    let m := r.torus (reindexMu e p.mu)
    m ∈ (B v h).orbit ∧ ∀ σ ∈ Endoscopy.Global.inertia v,
      r.weyl (reindexW e (value p (r.restrict σ))) ∈ (R.target v).central m

/-- Tests on the entire parameter space and the character comparison on
actual rational classes. The two abstract test theorems are separate inputs. -/
def ParameterTestsStatement : Prop :=
  ParameterEllipticityStatement → CentralCharacterStatement →
  (∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D} (C : Comparison M)
    (p : MW.Parameter A D),
    let x := C.phi (Quotient.mk (MW.conjugacy A D) p)
    (∀ Y : Cocharacters M.coords, Y.Elliptic x ↔ FixedCentre M Y p.val = Y.ambient) ∧
    (x ∈ centralClasses M.coords ↔ CentralPoint (A := A) p.val.mu D)) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {I : Input F V}
    (P : I.Parameters) {L : QuasiSplitChart F} {A : MW.Frame L}
    {D : TwistedInnerForm I.X.twist L} {M : Model A D} (C : Comparison M)
    (e : M.coords = P.source),
    (∀ p : MW.Parameter A D,
      let x := reindex e (C.phi (Quotient.mk (MW.conjugacy A D) p))
      (x ∈ P.exceptional ↔ I.X.Particular ∧ CentralPoint (A := A) p.val.mu D) ∧
      ∀ R : P.Outside,
        (∀ (v : FinitePlace F) (w : (R.target v).W),
          IsLocallyConstant (fun σ => (R.target v).gal σ w)) →
        (R.Good x ↔ GoodOrbit R (reindexMu e p.val.mu)) ∧
        ∀ B : R.Charts, R.Criterion B →
          (R.GoodLevel x ↔ GoodOrbit R (reindexMu e p.val.mu) ∧ LevelTests R B e p.val)) ∧
    ∀ (J : ClassComparison I.X.group.reductive C) (K : (withClasses P J e).Characters),
      K.RationalComparison → ∀ a : MW.Semisimple I.X.twist,
      let b : I.Point := J.point a
      K.Admissible (reindex e (C.phi (chiOrd I.X.group.reductive A D
        (MW.cls I.X.group.reductive a)))) ↔
        Trivial K.omega (twistedCenter I.X.twist) ∧
        Trivial (pullback K.omega (Input.connectedInclusion (A := I) b))
          (center (Input.connectedGroup (A := I) b))

end Langlands.Stabilization.Descent.PrenormParameters
