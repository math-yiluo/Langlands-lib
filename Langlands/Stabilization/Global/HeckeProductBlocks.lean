import Langlands.Stabilization.Global.HeckeProductRows

/-! # Leading blocks from product orbit equations -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

structure ProductLemmas : Prop where
  place : PlaceTestsStatement
  family : HeckeFamilyProductStatement.{u,i,r}
  single : HeckeLocalStatement.{j,p,w,t,y}
  rows : HeckeProductRowsStatement.{u,i,r,k,z,j,p,w,t,y}
  leading : LeadingOrbitSumsStatement.{k,k,0,0,0}
  positive : HeckePositiveStatement.{u,i,r,k,z}

namespace FamilySystem.PositiveExpansion

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : PositiveExpansion.{u,i,r,k,z} A}

namespace Localization
variable (K : Localization.{u,i,r,j,p,w,t,y,k,z} E)

structure Regular : Prop where
  inputs : K.Inputs
  finite : ∀ v, (K.R v).FiniteBlocks
  triangular : ∀ v, (K.R v).Triangular

/-- One product family suffices for each probe. The indices of the
block come from unramified pairs for the same set of places. -/
def HasBlock (l : E.I) : Prop :=
  ∃ B : E.OrbitBlock, l ∈ B.indices ∧ B.S = K.S ∧
    ∀ i ∈ B.indices, i ∈ K.active ∧ (B.probe i).size = 1 ∧
      (∀ b, (B.probe i).coeff b = 1 ∧ ∃ X, K.assemble X ((B.probe i).test b))

end Localization

/-- Every pair can be included by choosing a suitable set of places.
No common finite set for the whole expansion is required. -/
def Localizes (E : PositiveExpansion.{u,i,r,k,z} A) : Prop :=
  ∀ l : E.I, ∃ K : Localization.{u,i,r,j,p,w,t,y,k,z} E, K.Regular ∧ l ∈ K.active

end FamilySystem.PositiveExpansion

/-- Arthur's Proposition 3.5.1, with the local and global harmonic
analysis inputs in `Localization.Regular` and the bound on the expansion. -/
def HeckeProductBlocksStatement : Prop :=
  ProductLemmas.{u,i,r,k,z,j,p,w,t,y} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a} (E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A),
    E.Bounded →
    (∀ K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E,
      K.Regular → ∀ l ∈ K.active, K.HasBlock l) ∧
    (FamilySystem.PositiveExpansion.Localizes.{u,i,r,k,z,j,p,w,t,y} E → E.Isolates ∧
      ((∀ Y, ∑' e, E.piece e Y = 0) → ∀ l, E.c l = 0))

end Langlands.Stabilization.Global
