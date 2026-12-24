import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.Endoscopy.MW.Parabolic
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # The stable geometric expansion of MW VI.5.9 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme Endoscopy.MW Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Descend a stable functional to the stable test quotient. -/
def Input.descend (A : Input F V) (d : Dist A.ordinary) (h : A.IsStable d) : Dist A.stable :=
  A.stable.kernel.liftQ d h

namespace System

variable (S : System.{u} F V) (i : S.Inner)

/-- Levi spaces containing a fixed maximal split torus in the quasi-split
inner case, with compatible entries for their coefficients and stable weighted
forms on the chosen orbital coordinates. -/
structure Expansion where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  a : T.toGrp ⟶ (S.input i.val).X.group.G
  maximal : IsMaximalSplitTorus a
  J : Type
  [finite : Fintype J]
  levi : J → LeviSpace (S.input i.val).X.twist
  inside : ∀ j, T.toGrp ⟶ (levi j).M
  compatible : ∀ j, inside j ≫ (levi j).m = a
  distinct : ∀ j k, SubgroupFunctor.range (levi j).m = SubgroupFunctor.range (levi k).m → j = k
  exhaustive : ∀ (L : LeviSpace (S.input i.val).X.twist) (b : T.toGrp ⟶ L.M), b ≫ L.m = a →
    ∃ j, SubgroupFunctor.range (levi j).m = SubgroupFunctor.range L.m
  index : J → S.Inner
  identify : ∀ j, (S.input (index j).val).X.group.G ≅ (levi j).M
  equivariant : ∀ j, (S.input (index j).val).X.twist.hom ≫ (identify j).hom =
    (identify j).hom ≫ (levi j).origin.actM.hom
  stable : ∀ j O, (S.input (index j).val).IsStable (S.SA (index j) O)
  weighted : ∀ j, Dist (S.input (index j).val).stable →ₗ[ℂ] Dist (S.input i.val).stable

attribute [instance] Expansion.finite

namespace Expansion

variable {S i} (E : S.Expansion i)

abbrev group (j : E.J) := S.input (E.index j).val

def ratio (j : E.J) : ℂ :=
  (Nat.card (relativeWeylGroup (E.inside j)) : ℂ) / Nat.card (relativeWeylGroup E.a)

/-- The weighted distribution for a single stable class on a Levi. -/
def term (j : E.J) (O : (E.group j).Class) : Dist (S.input i.val).stable :=
  E.weighted j ((E.group j).descend (S.SA (E.index j) O) (E.stable j O))

/-- Sum evaluated on a given stable test. Finiteness is pointwise in the test. -/
def Sgeom (f : (S.input i.val).stable.Q) : ℂ :=
  ∑ j, E.ratio j * ∑ᶠ O, E.term j O f

end Expansion
end System

end Langlands.Stabilization.Descent.GeometricCoefficients
