import Langlands.Stabilization.Global.HeckeOutsideVectors
import Langlands.Stabilization.Global.LiftedDescent

/-! # Localizing a supplementary expansion on a Hecke system -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global
universe u i s h m j v w t o p k z y d a₁ b₁ c₁ y₁ t₁ g

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {I : Type i}
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {C : ComponentTerms.{s,h}} {B : SpectralSide.{s,h,m,j} C}
  {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {q : Place F}

/-- Ordinary inducing blocks for each finite selection of the distinguished
basis characters, including the outer transports on their actions. -/
def FamilySystem.AtPlace.Inducing
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {D : HeckeData F G}
    {A : FamilySystem.{u,i,0} D L a} {e : A.E}
    (Y : FamilySystem.AtPlace.{u,i,0,s,h,v,w,t,o,p,y} A e q P) : Prop :=
  ∀ T : Finset P.T, ∃ (U : Submodule ℂ (PlaceGroupPoints F (A.group e) q → ℂ))
    (M : StandardTraces.{t,g} Y.volume U ↥T),
    Nonempty (M.Blocks.{t,g,y,y₁,t₁} (fun τ => Y.basis τ.val))

namespace HeckeSystem
variable (H : HeckeSystem X I) (datum : I → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
  {e : I} (Y : FamilySystem.AtPlace.{u,i,0,s,h,v,w,t,o,p,y} (H.family datum ell σ) e q P)
  (E : FamilySystem.Expansion.{u,i,0,s,h,m,j,k,z} (H.family datum ell σ) B)

/-- Data at one set of places. The same marking of the local rows is
used for the standard character formulas and for the lifted placements. -/
def RowsAt (K : FamilySystem.PositiveExpansion.Localization.{u,i,0,d,a₁,b₁,c₁,y₁,k,z} E.positive) :
    Prop :=
  K.B.source.K = X.U.K ∧ X.V ⊆ finitePlacesIn K.S ∧ H.active (finitePlacesIn K.S) ⊆ K.U ∧
  ∃ (central : ∀ v, (K.R v).J → Prop) (hq : q ∈ K.S),
    Nonempty (K.RowModels.{u,i,k,z,d,a₁,b₁,c₁,y₁,t₁} central) ∧
    ∀ he : e ∈ K.U, ∀ τ, ¬P.trivialR τ →
      let v : K.S := ⟨q,hq⟩
      (K.R v).Placed.{d,a₁,b₁,c₁,y,t₁,y₁} (central v) (Y.basis τ)
        (fun X => K.target v ⟨e,he⟩ (X.val (K.loc v ⟨e,he⟩)))

/-- The prescribed rows can be formed through any given finite set and
any given datum, with its outside unit contained in its Hecke level. -/
def CofinalRows : Prop :=
  ∀ (j : I) (V : Finset (Place F)),
    ∃ K, H.RowsAt.{u,i,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,t₁} datum ell σ Y E K ∧ V ⊆ K.S ∧
      ∃ hj : j ∈ K.U, ∀ p ∉ finitePlacesIn K.S, (K.B.target ⟨j,hj⟩).K p ≤ (H.Y j).U.K p

end HeckeSystem

/-- Comparison results and the trace identities used for the supplementary
place and for the ordinary standard characters. -/
structure HeckeSupplementaryLemmas : Prop where
  comparison : HeckeComparisonRowsStatement.{u,i,k,z,d,a₁,b₁,c₁,y₁,t₁}
  rows : ComparisonRowLemmas.{u,i,k,z,d,a₁,b₁,c₁,y₁,t₁}
  outside : HeckeOutsideVectorsStatement.{u,i,0,k,z,d,a₁,b₁,c₁,y₁}
  localization : HeckeLocalizationStatement.{u,i,0,k,z,d,a₁,b₁,c₁,y₁,d,s,h,m,j,v,w,t,o,p,y}
  regular : LocalizationLemmas.{u,i,0,k,z,d,a₁,b₁,c₁,y₁,d}
  descent : LiftedDescentStatement.{d,a₁,b₁,c₁,y,t₁,y₁}
  average : LiftedAverageStatement.{0,y₁,y,y₁,t₁}
  levi : LiftedAverageStatement.{0,y₁,y₁,y₁,t₁}
  standard : LiftedAverageStatement.{t,g,y,y₁,t₁}
  ideal : TraceClassIdealStatement.{y,y}
  idealRow : TraceClassIdealStatement.{y₁,y₁}
  linear : OperatorTraceLinearityStatement.{y}
  cyclic : OperatorTraceCyclicityStatement.{y₁,y}
  cyclicRow : OperatorTraceCyclicityStatement.{y₁,y₁}

/-- The cofinal family of local products covers every spectral index with
its supplementary character comparisons. The ordinary inducing blocks
realize the standard models for interpolation. -/
def HeckeSupplementaryStatement : Prop :=
  HeckeSupplementaryLemmas.{u,i,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,t₁,g} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {I : Type i}
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {C : ComponentTerms.{s,h}} {B : SpectralSide.{s,h,m,j} C}
    {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {q : Place F}
    (H : HeckeSystem X I) (datum : I → EndoscopicDatum L a)
    (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
    {e : I} (Y : FamilySystem.AtPlace.{u,i,0,s,h,v,w,t,o,p,y} (H.family datum ell σ) e q P)
    (E : FamilySystem.Expansion.{u,i,0,s,h,m,j,k,z} (H.family datum ell σ) B),
    H.Admissible → H.CofinalRows.{u,i,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,t₁} datum ell σ Y E →
    FamilySystem.AtPlace.Inducing.{u,i,s,h,v,w,t,o,p,y,y₁,t₁,g} Y →
    (∀ l : E.I, ∀ V : Finset (Place F),
      ∃ A : FamilySystem.Expansion.AtLocalization.{u,i,0,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,d} Y E,
        V ⊆ A.K.S ∧ l ∈ A.K.active) ∧
    FamilySystem.AtPlace.StandardModels.{u,i,0,s,h,v,w,t,o,p,y,g} Y

end Langlands.Stabilization.Global
