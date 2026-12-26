import Langlands.Stabilization.Descent.CentralizerDescent
import Langlands.Stabilization.TwistedElliptic.RationalExpansion
import Langlands.Global.AdelicLocalDensity

/-! # The central character test for invariant coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Global.AdelicGroupPoints GroupScheme TwistedElliptic

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {G : GroupScheme (Spec (CommRingCat.of F))}

namespace CentreTest

def pullback {H : GroupScheme (Spec (CommRingCat.of F))} (χ : Character G)
    (f : H ⟶ G) : Character H :=
  χ.comp (AdelicGroupPoints.map F H G f)

def points (Z : SubgroupFunctor G) (v : Place F) : Subgroup (PlaceGroupPoints F G v) :=
  Z.carrier ((algSpec (CommRingCat.of F)).obj (op (placeCompletion F v)))

/-- Triviality on the actual adelic points of a subgroup functor. -/
def Trivial (χ : Character G) (Z : SubgroupFunctor G) : Prop :=
  ∀ g : AdelicGroupPoints F G, g ∈ Z.carrier ((algSpec (CommRingCat.of F)).obj
    (op (CommAlgCat.of F (AdeleRing (𝓞 F) F)))) → χ g = 1

def LocallyTrivial [IsAffine G.X.left] (χ : Character G) (Z : SubgroupFunctor G)
    (v : Place F) : Prop :=
  ∀ g ∈ points Z v, χ (ofPlace F G v g) = 1

end CentreTest

namespace Input

attribute [local instance] fullGroupSmooth fullGroupAffine

variable {A : Input F V}

/-- Inclusion of the connected centralizer at a rational semisimple point. -/
def connectedInclusion (a : A.Point) : connectedGroup (A := A) a ⟶ A.G :=
  identityComponentι _ ≫ (Centralizer.full A.X.group.reductive A.X.twist a.val).hom

namespace Parameters

open CentreTest

variable (P : A.Parameters)

/-- The character of the ambient group and the pairs of VII.1.1–1.2. -/
structure Characters where
  omega : Character A.G
  rational : TrivialOnRational omega
  group : P.Param → GroupScheme (Spec (CommRingCat.of F))
  reductive : ∀ x, IsConnectedReductive (group x)
  associated : ∀ x, Character (group x)
  automorphic : ∀ x, TrivialOnRational (associated x)

namespace Characters

variable {P} (K : P.Characters)

/-- The two restrictions in VII.3.7 (4). -/
def Admissible (x : P.Param) : Prop :=
  Trivial K.omega (twistedCenter A.X.twist) ∧ Trivial (K.associated x) (center (K.group x))

/-- Transfer of the central restriction between inner forms, place by place. -/
def RationalComparison : Prop :=
  ∀ (a : A.Point) (v : Place F),
    let x := P.chi ⟨_, Set.mem_range_self a⟩
    let H := connectedGroup (A := A) a
    letI := (K.reductive x).isAffineHom
    letI := isAffine_of_isAffineHom (K.group x).X.hom
    letI := isAffine_of_isAffineHom H.X.hom
    ∃ e : ↥(points (center (K.group x)) v) ≃* ↥(points (center H) v), ∀ z,
      K.associated x (ofPlace F (K.group x) v z.val) =
      K.omega (AdelicGroupPoints.map F H A.G (connectedInclusion (A := A) a)
        (ofPlace F H v (e z).val))

/-- VI.2.3 (iv) on a rational summand. -/
def RationalSupport : Prop :=
  ∀ a : A.Point, P.coeff ⟨A.globalOrbit a, Set.mem_range_self a⟩ ≠ 0 →
    Trivial K.omega (twistedCenter A.X.twist) ∧
    Trivial (pullback K.omega (connectedInclusion (A := A) a))
      (center (connectedGroup (A := A) a))

end Characters

end Parameters

end Input

open CentreTest

/-- Local criterion for the adelic restrictions and VII.1.9 (3). -/
def CentralCharacterStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] (χ : Character G) (Z : SubgroupFunctor G), Z.IsClosedRepresentable →
      (Trivial χ Z ↔ ∀ v, LocallyTrivial χ Z v)) ∧
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A : Input F V)
    (P : A.Parameters) (K : P.Characters), K.RationalComparison → K.RationalSupport →
      ∀ x, ¬ K.Admissible x → P.invariant x = 0

end Langlands.Stabilization.Descent.GeometricCoefficients
