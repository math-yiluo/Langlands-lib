import Langlands.Stabilization.Global.OrbitProducts
import Langlands.Stabilization.Global.SupplementarySections
import Langlands.Stabilization.Global.StandardTraceInterpolation

/-! # Supplementary vanishing from localized character expansions -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i r s h m j v w t o p k z y d a₁ b₁ c₁ y₁ n g

namespace FamilySystem

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {C : ComponentTerms.{s,h}} {A : FamilySystem.{u,i,r} D L a}
  {B : SpectralSide.{s,h,m,j} C} {P : PlaceExpansion.{s,h,v,w,t,o,p} C}
  {e : A.E} {q : Place F} (Y : AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P)

/-- Standard character expansions on ordinary tests for every finite list
of distinguished orbits, with the averaged lifted trace formula. -/
def AtPlace.StandardModels : Prop :=
  ∀ T : Finset P.T, ∃ (U : Submodule ℂ (PlaceGroupPoints F (A.group e) q → ℂ))
    (M : StandardTraces.{t,g} Y.volume U ↥T), M.Realizes (fun τ => Y.basis τ.val)

namespace Expansion
variable (E : Expansion.{u,i,r,s,h,m,j,k,z} A B)

/-- Retain the individual irreducibles and regard their characters as
functions on compatible families via the given identification. -/
def positive : PositiveExpansion.{u,i,r,k,z} A where
  volume := E.volume
  I := E.I
  coord l := E.coord (E.part l)
  rep := E.rep
  irreducible := E.irreducible
  c := E.c
  nonneg := E.nonneg

/-- Localizations including the distinguished place and the identification of
supplementary traces with individual occurrences in its local expansion. -/
structure AtLocalization where
  K : PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E.positive
  inputs : K.Inputs
  finite : ∀ v, (K.R v).FiniteBlocks
  place : q ∈ K.S
  model : ∀ v, PositiveCharacters.LocalRows.{b₁,d,n} (K.P v).I
  orbit : ∀ v, (K.R v).Orbit ≃ (model v).Orbit
  leading : ∀ v l, orbit v ((K.R v).leading l) = (model v).leading l
  entry : ∀ v o l, (K.R v).entry o l = (model v).entry (orbit v o) l
  supplement : ∀ he : e ∈ K.U, ∀ τ, ¬P.trivialR τ →
    let v : K.S := ⟨q, place⟩
    ∃ j : (K.R v).J, ¬(model v).trivial (orbit v ((K.R v).orbit j)) ∧
      ∃ z : ℂ, ∀ X : (K.system v).Fam,
        (Y.basis τ).value (K.target v ⟨e, he⟩ (X.val (K.loc v ⟨e, he⟩))) =
          z * (K.R v).trace j X

end Expansion
end FamilySystem

/-- Earlier comparison lemmas used before any same-degree endoscopic
classification. -/
structure SupplementaryLemmas : Prop where
  place : PlaceTestsStatement
  family : HeckeFamilyProductStatement.{u,i,r}
  single : HeckeLocalStatement.{d,a₁,b₁,c₁,y₁}
  rows : HeckeProductRowsStatement.{u,i,r,k,z,d,a₁,b₁,c₁,y₁}
  positive : HeckePositiveStatement.{u,i,r,k,z}
  leading : LeadingOrbitSumsStatement.{k,k,0,0,0}
  sections : SupplementarySectionsStatement.{u,i,r,k,z,d,a₁,b₁,c₁,y₁}
  orbits : OrbitProductsStatement.{u,i,r,k,z,0,d,n,s,h,m,j,v,w,t,o,p}
  traces : SupplementaryTracesStatement.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y}
  standard : StandardTraceInterpolationStatement.{t,g,y}
  separation : Spectral.FiniteRankSeparationStatement.{0,g,0}
  interpolation : LocalTraceInterpolationStatement.{0,0,0,0,0}

/-- The supplementary version of the product argument, with the full
coefficient conclusion for the expansion into irreducibles. -/
def SupplementaryProductsStatement : Prop :=
  SupplementaryLemmas.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,n,g} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{s,h}} {A : FamilySystem.{u,i,r} D L a}
    {B : SpectralSide.{s,h,m,j} C} {P : PlaceExpansion.{s,h,v,w,t,o,p} C}
    {e : A.E} {q : Place F} (Y : FamilySystem.AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P)
    (E : FamilySystem.Expansion.{u,i,r,s,h,m,j,k,z} A B),
    (∀ X, Y.test (B.member X) = A.member e (E.families X)) → E.Bounded →
    (∀ l : E.I, ∃ H : FamilySystem.Expansion.AtLocalization.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,n}
      Y E, l ∈ H.K.active) →
    E.Isolates P ∧
    (Function.Surjective (A.member e) → E.Presents →
      FamilySystem.AtPlace.StandardModels.{u,i,r,s,h,v,w,t,o,p,y,g} Y →
      B.Embeds ∧ B.SupplementaryVanishing P ∧
      ∀ (U : Finset P.T) (d : P.T → P.Hw → ℂ),
        (∀ τ ∈ U, P.trivialR τ → ∀ g, d τ g = 0) →
        (∀ X f g, B.member X = P.prod f g → B.lhs X = ∑ τ ∈ U, d τ g * P.Θ τ f) →
        ∀ l, E.c l = 0)

end Langlands.Stabilization.Global
