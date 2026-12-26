import Langlands.Stabilization.Descent.ExpansionSupport
import Langlands.Stabilization.Descent.ParameterEllipticity
import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Ellipticity on both sides of the parameter expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme StableParameters TwistedElliptic

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Cocharacter coordinates for a central split torus of the group `H` over
the parameter `x`. Cocharacters central in the ambient group are Weyl fixed. -/
structure SplitCoordinates {C : Coordinates F} (L : Cocharacters C) (x : Stab C)
    {H G : GroupScheme (Spec (CommRingCat.of F))} (incl : H ⟶ G) where
  pair : Pair C
  represents : pair.classOf = x
  T : CommGroupScheme (Spec (CommRingCat.of F))
  b : T.toGrp ⟶ H
  split : IsCentralSplitTorus b
  coord : cocharacterLattice T →+ L.Y
  spans : L.fixedCentre pair = (Submodule.span ℚ (Set.range coord) : Set L.Y)
  central : ∀ c : cocharacterLattice T, IsCentral (CommGroupScheme.groupHom c ≫ b ≫ incl) →
    ∀ w, L.weyl w (coord c) = coord c

namespace Input.Parameters

variable {A : Input F V} (P : A.Parameters)

/-- Support condition VI.2.3 (5) on individual rational classes. -/
def RationalEllipticity (R : P.Outside) : Prop :=
  ∀ a : A.Point, let C : A.GlobalClass := ⟨A.globalOrbit a, Set.mem_range_self a⟩
    R.Good (P.label C) → P.coeff C ≠ 0 →
    TwistedElliptic.IsElliptic A.X.group.reductive A.X.twist a.val

/-- Split directions in the stable centralizer of each rational representative. -/
def RationalCoordinates (L : Cocharacters P.source) : Prop :=
  ∀ a : A.Point, Nonempty (SplitCoordinates L (P.chi ⟨_, Set.mem_range_self a⟩)
    (Centralizer.stableι A.X.group.reductive A.X.twist a.val))

end Input.Parameters

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters) (D : P.Centralizers)

/-- Realizations at the chosen inner centralizers and comparison of the
ambient fixed spaces for each endoscopic datum. -/
structure SplitModels where
  space : ∀ i, Cocharacters (P.data i).source
  inner : ∀ (i : S.Inner) x, SplitCoordinates (space i.val) x (D i x).model.inclusion
  compare : ∀ i j, (space (S.child i j).val).Comparison (space i) (P.norm i j)

/-- The ellipticity test of VII.3.7 (2) for both distributions. -/
def EllipticSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D),
    (∀ i x, P.Contributor R D i x → (L.space i).Elliptic x) ∧
    (∀ i, (P.data i).RationalCoordinates (L.space i) → (P.data i).RationalEllipticity (R i) →
      ∀ x, (R i).Good x → (P.data i).invariant x ≠ 0 → (L.space i).Elliptic x) ∧
    (P.LocalDiagrams → P.OutsideChanges R → P.DescentGerms R D →
      ∀ i, (P.data i).RationalCoordinates (L.space i) → (P.data i).RationalEllipticity (R i) →
      ∀ x, (R i).Good x → ¬ (L.space i).Elliptic x →
        (P.data i).invariant x = 0 ∧ P.expansion R D i x = 0)

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
