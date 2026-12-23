import Langlands.Stabilization.Global.HeckeProductRows

/-! # Realizing an orbit entry with additional local trace conditions -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace LocalFamily.Expansion.Rows
variable {A : LocalFamily.{j,p}} {P : A.Expansion} (R : P.Rows)

/-- The bound is fixed before the finite lists of characters and triples. -/
def Selects (o : R.Orbit) (b : A.Bound) : Prop :=
  ∀ (U : Finset P.I) (V : Finset R.J), ∃ X : A.Fam, b.Contains X ∧
    (∀ l ∈ U, P.character l X = R.entry o l) ∧
    ∀ a ∈ V, R.trace a X = if R.orbit a = o then 1 else 0

end LocalFamily.Expansion.Rows

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : A.PositiveExpansion}
  (K : E.Localization)

/-- The product realizes the full weighted row, with extra conditions on
individual local factors of this same product. -/
def Selects (o : K.Orbit) (b : A.FamilyBound) : Prop :=
  ∀ (T : Finset K.active) (V : ∀ v, Finset (K.R v).J), ∃ X Y,
    K.assemble X Y ∧ b.Contains Y ∧ K.Realizes o T Y ∧
    ∀ v, ∀ a ∈ V v, (K.R v).trace a (X v) = if (K.R v).orbit a = o v then 1 else 0

end FamilySystem.PositiveExpansion.Localization

/-- Simultaneous orbit selection for the character expansion and arbitrary
finite lists of supplementary triples. -/
def SupplementarySectionsStatement : Prop :=
  (∀ {A : LocalFamily.{j,p}} {P : LocalFamily.Expansion.{j,p,w,t} A}
    (R : LocalFamily.Expansion.Rows.{j,p,y,w,t} P),
    R.Interpolates → R.Sections → R.Expands → ∀ o, ∃ b, R.Selects o b) ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E),
    E.Bounded → K.Inputs → K.ProductRows → ∀ o, ∃ b, K.Selects o b

end Langlands.Stabilization.Global
