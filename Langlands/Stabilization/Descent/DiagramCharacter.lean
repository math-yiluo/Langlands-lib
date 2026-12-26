import Langlands.Stabilization.Descent.CentralCharacter
import Langlands.Stabilization.Descent.LevelComparison

/-! # Central restrictions from local diagrams -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Global.AdelicGroupPoints GroupScheme StableCorrespondence TwistedElliptic CentreTest

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace CentreTest

variable {k : Type} [Field k] [CharZero k] {B : Space k} (p : B.Point)

abbrev fixedGroup := (Centralizer.full B.reductive B.twist p.val).group

local instance fixedSmooth : Smooth (fixedGroup (B := B) p).X.hom :=
  Centralizer.fullSmooth B.reductive B.twist p.val
local instance fixedAffine : IsAffineHom (fixedGroup (B := B) p).X.hom :=
  Centralizer.fullAffine B.reductive B.twist p.val

/-- The connected centralizer over the field of the point. -/
abbrev connected := identityComponent (fixedGroup (B := B) p)

def includeConnected : connected (B := B) p ⟶ B.group :=
  identityComponentι _ ≫ (Centralizer.full B.reductive B.twist p.val).hom

abbrev centralPoints := (center (connected (B := B) p)).carrier
  (Over.mk (𝟙 (Spec (CommRingCat.of k))))

end CentreTest

namespace Input.Parameters.Characters

variable {A : Input F V} {P : A.Parameters} (K : P.Characters)
  (v : Place F) (p : (atCompletion A.X.space v).Point)

/-- Restriction of the local ambient character to the connected centralizer. -/
def value (z : rationalPoints (connected (B := atCompletion A.X.space v) p)) : Circle :=
  letI := A.X.group.reductive.isAffineHom
  letI := isAffine_of_isAffineHom A.G.X.hom
  K.omega (ofPlace F A.G v (A.coord v
    (rationalPoints.map (includeConnected (B := atCompletion A.X.space v) p) z)))

/-- Local character comparison at the point of a given stable parameter. -/
def Identifies (x : P.Param) : Prop :=
  letI := (K.reductive x).isAffineHom
  letI := isAffine_of_isAffineHom (K.group x).X.hom
  ∃ e : ↥(points (center (K.group x)) v) ≃*
      ↥(centralPoints (B := atCompletion A.X.space v) p), ∀ z,
    K.associated x (ofPlace F (K.group x) v z.val) = K.value v p (e z).val

/-- The maximal torus and the character identity used at a local diagram. -/
def Toral : Prop :=
  let H := connected (B := atCompletion A.X.space v) p
  IsConnectedReductive H ∧
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of (Geometric.AtPlace F v)))) (j : T.toGrp ⟶ H),
      IsMaximalTorus j ∧ ∀ t, K.value v p (rationalPoints.map j t) = 1

/-- Triviality on a diagram torus is needed only when a diagram exists. -/
def Diagram {B : Space (Geometric.AtPlace F v)}
    (d : Data (atCompletion A.X.space v) B) : Prop :=
  ∀ a b, Correspond d a b → K.Toral v a

end Input.Parameters.Characters

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters) (R : P.Places)

abbrev Characters := ∀ i, (P.data i).Characters

/-- Character and correspondence inputs at the localizations of the system. -/
structure CharacterDiagrams (E : P.OutsideChanges R) (K : P.Characters) where
  principal : ∀ i : S.Inner, Function.Surjective (P.data i.val).chi ∧
    ∀ g, (K i.val).omega g = 1
  ambient : ∀ i, (S.family i).J → Trivial (K i).omega (twistedCenter (S.input i).X.twist)
  inside : ∀ i (j : (S.family i).J) (v : V),
    (K i).Diagram v.val (((S.family i).term j).charts v)
  compare : ∀ i x (v : V) O, (P.data i).loc x v = (P.data i).localChi v O →
    ∀ p ∈ O.val, (K i).Identifies v.val p x
  chart : ∀ i (j : (S.family i).J) (v : FinitePlace F), (Sum.inr v : Place F) ∉ V →
    Data (atCompletion (S.input i).X.space (.inr v))
      (atCompletion (S.input (S.child i j).val).X.space (.inr v))
  outside : ∀ i j v h, (K i).Diagram (.inr v) (chart i j v h)
  compareOutside : ∀ i x (v : FinitePlace F), (Sum.inr v : Place F) ∉ V →
    ∀ O, ((R i).restriction v).onStab x = (R i).chi v O →
      ∀ p ∈ O.val, (K i).Identifies (.inr v) p x
  matching : ∀ i j v h Q,
    let y := (R (S.child i j).val).chi v Q
    let x := (E.norm i j v h).onStab y
    (E.charts i v h).Integral x → LevelChart.Inertial v x →
      ∃ O, Q ∈ StableCorrespondence.fibre (chart i j v h) O ∧ (R i).chi v O = x

/-- Character admissibility for the principal term and for corresponding
classes at good level in the two spaces. -/
def DiagramCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (E : P.OutsideChanges R) (K : P.Characters),
    P.CharacterDiagrams R E K →
    (∀ i : S.Inner, (K i.val).RationalComparison → ∀ x, (K i.val).Admissible x) ∧
    (∀ i (j : (S.family i).J) x y Q O, (P.norm i j).onStab y = x →
      (R i).GoodLevel x → (R (S.child i j).val).GoodLevel y →
      Q ∈ endoscopicClasses ((S.family i).term j).charts O →
      x ∈ (P.data i).fibre O → (K i).Admissible x)

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
