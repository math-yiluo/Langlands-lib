import Langlands.Stabilization.Global.HeckeProductBounds
import Langlands.Stabilization.Global.HeckeProductBlocks
import Langlands.Stabilization.Global.HeckeLocalRows
import Langlands.Stabilization.Global.LocalCuspidal
import Langlands.Stabilization.Global.SupplementaryProducts

/-! # Local character presentations for the global comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe u i r k z d a₁ b₁ c₁ y₁ n s h m j v w t o p y x

/-- Identification of integrated actions and lifts, allowing separate scalar
normalizations of the Haar measures and the representatives of the lifts. -/
def LiftedTrace.Matches {H H' : Type} [Group H] [Group H']
    [TopologicalSpace H] [TopologicalSpace H'] {M : HaarData H} {M' : HaarData H'}
    {Q : Submodule ℂ (H → ℂ)} {Q' : Submodule ℂ (H' → ℂ)}
    (T : LiftedTrace.{y₁} M Q) (U : LiftedTrace.{y} M' Q')
    {X : Type x} (f : X → Q) (g : X → Q') : Prop :=
  ∃ (a b : ℂ) (I : T.induction.V ≃L[ℂ] U.induction.V),
    (∀ α ξ, U.induction.act (g α) (I ξ) = a • I (T.induction.act (f α) ξ)) ∧
    ∀ ξ, U.R U.lift (I ξ) = b • I (T.R T.lift ξ)

namespace FamilySystem

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a}

namespace PositiveExpansion.Localization
variable {E : PositiveExpansion.{u,i,r,k,z} A}
  (K : Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E)

/-- The global orbital product formulas, local compatibility with restriction,
and the compact coordinates of the ordinary targets. -/
structure OrbitalData : Prop where
  factors : K.B.Factors
  transfer : ∀ v e f, (K.B.row v e).transfer (K.source v f) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).transfer f)
  stable : ∀ v e g, (K.B.row v e).stable (K.target v e g) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).stable g)
  compact : ∀ e, Nonempty (K.CompactCoordinates e)

/-- Character factorization and the action of the outside units. -/
structure SpectralProducts : Prop where
  tensor : ∀ X Y, K.assemble X Y → ∀ l : K.active,
    E.character l.val Y = K.character (K.label l) X
  ramified : ∀ X Y, K.assemble X Y → ∀ l ∉ K.active, E.character l Y = 0

/-- Local character formulas and bounded cuspidal images for one set of
places. No supplementary traces or distinguished member are specified. -/
structure Comparison where
  orbital : K.OrbitalData
  spectral : K.SpectralProducts
  model : ∀ v, PositiveCharacters.LocalRows.{b₁,d,n} (K.P v).I
  presentation : ∀ v, (K.R v).Presentation (model v)
  formula : ∀ v, (presentation v).Formula
  classes : ∀ v, (model v).FiniteClasses
  separates : ∀ v, (K.R v).Separates

end PositiveExpansion.Localization

namespace Expansion
variable {C : ComponentTerms.{s,h}} {B : SpectralSide.{s,h,m,j} C}
  {E : Expansion.{u,i,r,s,h,m,j,k,z} A B}
  {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {e : A.E} {q : Place F}

/-- An occurrence with the distinguished ambient coordinate and the same
lifted action on its tests for each nontrivial supplementary label. -/
def MatchesAt (Y : AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P)
    {K : PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E.positive}
    (D : PositiveExpansion.Localization.Comparison.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n} K)
    (hq : q ∈ K.S) : Prop :=
  ∀ he : e ∈ K.U, ∀ τ, ¬P.trivialR τ →
    let v : K.S := ⟨q,hq⟩
    let R := K.R v
    ∃ j : R.J, R.ambient j = K.loc v ⟨e,he⟩ ∧
      ((D.model v).trivial ((D.presentation v).orbit (R.orbit j)) →
        (Y.basis τ).lift ∈ (Y.basis τ).Z) ∧
      (R.lift j).Matches (Y.basis τ)
        (fun X : (K.system v).Fam => R.descend j (X.val (R.ambient j)))
        (fun X => K.target v ⟨e,he⟩ (X.val (K.loc v ⟨e,he⟩)))

end Expansion
end FamilySystem

/-- Results for the undistinguished localization argument. -/
structure LocalizationLemmas : Prop where
  bounds : HeckeProductBoundsStatement.{u,i,r,k,z,d,a₁,b₁,c₁,y₁}
  cuspidal : LocalCuspidalStatement.{d,a₁,b₁,c₁,y₁}
  linear : OperatorTraceLinearityStatement.{y₁}
  rows : HeckeLocalRowsStatement.{d,a₁,b₁,c₁,y₁,n,y₁}
  orbits : OrbitProductsStatement.{0,0,0,b₁,0,0,d,n,0,0,0,0,0,0,0,0,0}
  standard : StandardTraceInterpolationStatement.{0,y₁,y₁}
  separation : Spectral.FiniteRankSeparationStatement.{0,y₁,0}
  interpolation : LocalTraceInterpolationStatement.{0,0,0,0,0}

/-- Regular products, positive blocks on the spectral family space and
supplementary localizations from the same local character presentation. -/
def HeckeLocalizationStatement : Prop :=
  LocalizationLemmas.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a},
    (∀ {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
      (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E),
      FamilySystem.PositiveExpansion.Localization.Comparison.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n} K →
      K.Regular) ∧
    ∀ {C : ComponentTerms.{s,h}} {B : SpectralSide.{s,h,m,j} C}
      (E : FamilySystem.Expansion.{u,i,r,s,h,m,j,k,z} A B),
    (HeckeProductBlocksStatement.{u,i,r,k,z,d,a₁,b₁,c₁,y₁} →
      ProductLemmas.{u,i,r,k,z,d,a₁,b₁,c₁,y₁} → E.Bounded →
      FamilySystem.PositiveExpansion.Localizes.{u,i,r,k,z,d,a₁,b₁,c₁,y₁} E.positive →
      ∀ l, ∃ R : PositiveCharacters.OrbitBlock (Place F) E.character E.c, l ∈ R.indices) ∧
    (OperatorTraceCyclicityStatement.{y₁,y} → OperatorTraceLinearityStatement.{y} →
      ∀ {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {e : A.E} {q : Place F}
        (Y : FamilySystem.AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P)
        {K : FamilySystem.PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E.positive}
        (D : FamilySystem.PositiveExpansion.Localization.Comparison.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n} K)
        (hq : q ∈ K.S), FamilySystem.Expansion.MatchesAt (E := E) Y D hq →
      ∃ H : FamilySystem.Expansion.AtLocalization.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,n}
        Y E, H.K = K)

end Langlands.Stabilization.Global
