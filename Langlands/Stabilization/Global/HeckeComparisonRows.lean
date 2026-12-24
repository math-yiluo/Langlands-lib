import Langlands.Stabilization.Global.BlockEvaluation
import Langlands.Stabilization.Global.CuspidalSections
import Langlands.Stabilization.Global.HeckeRamified
import Langlands.Stabilization.Global.StandardTransition

/-! # Constructing a comparison on a finite set of places -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe u i k z d a₁ b₁ c₁ y t

namespace LocalFamily.Expansion
variable {A : LocalFamily.{d,a₁}} {P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A}

/-- The row data together with the occurrences of trivial classes. -/
abbrev Marked (P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A) :=
  Σ R : Rows.{d,a₁,y,b₁,c₁} P, R.J → Prop

/-- The prescribed rows are obtained from the standard composition series
by inverse transition and descent, preserving the triviality predicate. -/
def Rows.FromStandards (R : Rows.{d,a₁,y,b₁,c₁} P) (central : R.J → Prop) : Prop :=
  ∃ C : Composition.{d,a₁,b₁,c₁,y,t} P, ∀ n (hn : C.Inverse n),
    ∃ D : (C.standards hn).Descent, ∀ h : D.Leading,
      (⟨R, central⟩ : Marked P) = ⟨D.rows h, fun j => D.trivial (D.orbit j)⟩

end LocalFamily.Expansion

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G}
  {A : FamilySystem.{u,i,0} D L a} {E : A.PositiveExpansion.{u,i,0,k,z}}
  (K : Localization.{u,i,0,d,a₁,b₁,c₁,y,k,z} E)

/-- Local compatibility is checked on matching tests and on the stable
evaluations. All active data use the same source map at each place. -/
structure RowModels (central : ∀ v, (K.R v).J → Prop) where
  blocks : K.B.BlockRows
  twist : K.B.source.TwistPreserves
  tensor : K.TensorModel
  stable : ∀ v e g, (K.B.row v e).stable (K.target v e g) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).stable g)
  localMatch : ∀ v e f, ∃ g,
    ((K.system v).row (K.loc v e)).transfer f =
      ((K.system v).row (K.loc v e)).stable g ∧
    (K.B.row v e).transfer (K.source v f) = (K.B.row v e).stable (K.target v e g)
  standards : ∀ v, (K.R v).FromStandards.{d,a₁,b₁,c₁,y,t} (central v)
  charts : ∀ v o, Nonempty ((K.R v).CuspidalChart o)

end FamilySystem.PositiveExpansion.Localization

/-- Results on the individual factors, the outside units and the local
character expansions used to construct a comparison. -/
structure ComparisonRowLemmas : Prop where
  blocks : BlockEvaluationStatement.{u,i,0}
  products : OrbitalProductsStatement.{u,i,0}
  joint : JointTensorStatement
  assembly : HeckeFamilyProductStatement.{0,0,0}
  tests : PlaceTestsStatement
  ramified : HeckeRamifiedStatement.{u,i,0,k,z,d,a₁,b₁,c₁,y}
  tensor : HeckeTensorStatement.{z,c₁}
  globalBasis : OperatorTraceBasisStatement.{z,max c₁ z}
  localBasis : OperatorTraceBasisStatement.{c₁,c₁}
  linear : OperatorTraceLinearityStatement.{z}
  transition : StandardTransitionStatement.{d,a₁,b₁,c₁,y,t}
  rows : StandardRowsStatement.{d,a₁,b₁,c₁,y,t}
  fourier : StandardFourierStatement.{y,t}
  trace : RGroup.TraceStatement.{0,0,y,t}
  sections : CuspidalSectionsStatement.{d,a₁,b₁,c₁,y}

/-- The comparison on the actual Hecke family, retaining the identification
of trivial occurrences used by the supplementary character argument. -/
def HeckeComparisonRowsStatement : Prop :=
  ComparisonRowLemmas.{u,i,k,z,d,a₁,b₁,c₁,y,t} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {I : Type i}
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (H : HeckeSystem X I) (datum : I → EndoscopicDatum L a)
    (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G),
    H.Admissible →
    ∀ {E : FamilySystem.PositiveExpansion.{u,i,0,k,z} (H.family datum ell σ)}
      (K : FamilySystem.PositiveExpansion.Localization.{u,i,0,d,a₁,b₁,c₁,y,k,z} E)
      (central : ∀ v, (K.R v).J → Prop),
      K.RowModels.{u,i,k,z,d,a₁,b₁,c₁,y,t} central →
      K.B.source.K = X.U.K → X.V ⊆ finitePlacesIn K.S → H.active (finitePlacesIn K.S) ⊆ K.U →
      ∃ D : FamilySystem.PositiveExpansion.Localization.Comparison.{u,i,0,k,z,d,a₁,b₁,c₁,y,d} K,
        ∀ v j, (D.model v).trivial ((D.presentation v).orbit ((K.R v).orbit j)) ↔ central v j

end Langlands.Stabilization.Global
