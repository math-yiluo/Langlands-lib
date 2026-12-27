import Langlands.Endoscopy.Nonstandard.Triple
import Langlands.Endoscopy.Weighted.ScalarPinning
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Detecting localization of a nonstandard triple on the coroots -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open GroupScheme Endoscopy.Weighted Endoscopy.Nonstandard

variable {F E K L : Type} [Field F] [Field E] [Field K] [Field L]
  [Algebra F E] [Algebra K L] [Algebra F K]
  {A B : DiagramPinned F E} {P Q : DiagramPinned K L}

/-- A comparison of the chosen tori over the extended ground field.
The root indices are checked on the geometric cocharacters below. -/
structure TorusExtension (A : DiagramPinned F E) (P : DiagramPinned K L) where
  group : P.group ≅ (GroupScheme.baseChange (algebraBaseMap F K)).obj A.group
  torus : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj A.pin.torus ≅ P.pin.torus
  square : CommGroupScheme.groupHom torus.hom ≫ P.pin.inclusion ≫ group.hom =
    (GroupScheme.baseChange (algebraBaseMap F K)).map A.pin.inclusion
  index : A.datum.I ≃ P.datum.I
  simple : ∀ i, i ∈ A.datum.simple ↔ index i ∈ P.datum.simple

variable [Algebra F L] [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]

namespace TorusExtension

variable (a : TorusExtension A P)

/-- First extend the split torus, then use the two tower comparisons. -/
def geometric :
    (CommGroupScheme.baseChange (algebraBaseMap E L)).obj A.pin.toSplitPinning.torus ≅
      P.pin.toSplitPinning.torus :=
  ScalarPinning.torusIso K L A.pin ≪≫
    (CommGroupScheme.baseChange (algebraBaseMap K L)).mapIso a.torus

def push : A.datum.Y ≃ₗ[ℤ] P.datum.Y :=
  ((cocharacterLattice.baseChangeEquiv (algebraBaseMap E L) A.pin.toSplitPinning.torus
    A.pin.isSplitTorus).trans (cocharacterLattice.congr a.geometric)).toIntLinearEquiv

def Coroots : Prop :=
  ∀ i, a.push (A.datum.datum.coroot i) = P.datum.datum.coroot (a.index i)

def rational : A.datum.YQ ≃ₗ[ℚ] P.datum.YQ := a.push.baseChange ℤ ℚ _ _

end TorusExtension

/-- The global rational isomorphism induces the specified local one. -/
def Localizes (T : Triple A B) (U : Triple P Q)
    (a : TorusExtension A P) (b : TorusExtension B Q) : Prop :=
  ∀ y, b.rational (T.j.push y) = U.j.push (a.rational y)

/-- MW VI.5.6 (1)–(3), compatibility of the signed-root data with
scalar extension between two given triples. -/
def NonstandardLocalizationStatement : Prop :=
  ∀ {F E K L : Type} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra K L] [Algebra F K] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [IsScalarTower F K L]
    {A B : DiagramPinned F E} {P Q : DiagramPinned K L}
    (T : Triple A B) (U : Triple P Q) (a : TorusExtension A P) (b : TorusExtension B Q),
    a.Coroots → b.Coroots →
    (Localizes T U a b ↔ ∀ i, a.index (T.τ i) = U.τ (b.index i) ∧ T.b i = U.b (b.index i))

end Langlands.Stabilization.Descent.Nonstandard
