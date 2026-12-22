import Langlands.Stabilization.Descent.TamagawaTriangle
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Complex.Basic

/-! # Adelic and character complexes in the index calculation -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Descent

open TwistedElliptic GroupScheme

universe u

namespace Tamagawa

variable {F : Type u} [Field F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Characters over the algebraic closure, in multiplicative notation. -/
abbrev XStar := Multiplicative (characterLattice
  ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T))

/-- The canonical transport action on geometric characters. -/
def xAction : Gal F →* Monoid.End (XStar T) where
  toFun σ := AddMonoidHom.toMultiplicative
    (characterLattice.galoisRepresentation F (AlgebraicClosure F) T σ).toAddMonoidHom
  map_one' := by
    rw [map_one]
    rfl
  map_mul' σ τ := by
    rw [map_mul]
    rfl

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Pull back geometric characters along a ground field map. -/
def xPull (f : T.toGrp ⟶ U.toGrp) : XStar U →* XStar T :=
  AddMonoidHom.toMultiplicative (characterLattice.pullback
    ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
      (Additive.ofMul f : T ⟶ U))).toAddMonoidHom

theorem xPull_action (f : T.toGrp ⟶ U.toGrp) (σ : Gal F) (x : XStar U) :
    xPull f (xAction U σ x) = xAction T σ (xPull f x) :=
  congrArg Multiplicative.ofAdd
    (characterLattice.galoisRepresentation_naturality F (AlgebraicClosure F)
      (Additive.ofMul f : T ⟶ U) σ x.toAdd).symm

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- `X*(V) → X*(T)` in degrees `-1,0`. -/
def torusCharacters : CoeffComplex (Gal F) where
  A := PUnit
  B := XStar R.V
  C := XStar R.T
  α := 1
  β := xAction _
  «γ» := xAction _
  f := 1
  g := xPull R.v
  naturalF := by intros; simp
  naturalG := xPull_action _
  complex _ := map_one _

/-- `X*(V) → X*(Tsc)` in degrees `-1,0`. -/
def coverCharacters : CoeffComplex (Gal F) where
  A := PUnit
  B := XStar R.V
  C := XStar R.Tsc
  α := 1
  β := xAction _
  «γ» := xAction _
  f := 1
  g := (xPull R.r).comp (xPull R.v)
  naturalF := by intros; simp
  naturalG σ x := by
    simp only [MonoidHom.comp_apply, xPull_action]
  complex _ := map_one _

instance : Subsingleton (torusCharacters R).A := inferInstanceAs (Subsingleton PUnit)
instance : Subsingleton (coverCharacters R).A := inferInstanceAs (Subsingleton PUnit)

/-- The morphism `(1,r*)` in VII.7.14(2). -/
def dualRestriction : (torusCharacters R).Map (coverCharacters R) where
  a := 1
  b := MonoidHom.id _
  c := xPull R.r
  actA _ _ := rfl
  actB _ _ := rfl
  actC := xPull_action _
  squareF _ := rfl
  squareG _ := rfl

end Tamagawa

open Tamagawa

/-- Passage from the adelic index to the dual restriction index by the
degree-two pairings of Kottwitz and Shelstad. -/
def TamagawaDualityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} (R : TorusResolution i) [Finite (coverCharacters R).H0]
    (a : (coverPair R).H0 ≃* ((coverCharacters R).H0 →* ℂˣ))
    (b : (torusPair R).H0 →* ((torusCharacters R).H0 →* ℂˣ)),
    VanishesTwo R.shiftedStable.classes → R.shiftedAmbient.DiscreteAction →
    Function.Injective b →
    (∀ x y, b ((toTorus R).onH0 x) y = a x ((dualRestriction R).onH0 y)) →
    (∃ e : R.DegreeOneCokernel ≃*
        (((coverCharacters R).H0 ⧸ (dualRestriction R).onH0.range) →* ℂˣ),
      ∀ x : R.AmbientClassH1, ∀ y : (coverCharacters R).H0,
        e (QuotientGroup.mk' R.shiftedInclusion.onH0.range x)
          (QuotientGroup.mk' (dualRestriction R).onH0.range y) = a ((toCover R).onH0 x) y) ∧
    R.d = (dualRestriction R).onH0.range.index

end Langlands.Stabilization.Descent
