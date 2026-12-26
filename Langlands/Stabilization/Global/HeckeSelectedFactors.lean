import Langlands.Stabilization.Global.HeckeLocalFactors
import Langlands.Global.AdelicLocalInclusion

/-! # Selecting the local factors of the outside fixed spectrum -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y t

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} A} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

/-- Label set determined by the level and the action, independently of any
previous choice of active labels. -/
def fixedLabels : Set E.I := {l | ∃ h : E.coord l ∈ K.U, ∃ x, x ≠ 0 ∧
  (E.rep l).Fixed (K.B.target ⟨_,h⟩).outsideUnits x}

abbrev fixedDatum (l : K.fixedLabels) : K.U := ⟨E.coord l.val, l.property.choose⟩

/-- Occurrence of a local label on the restriction to the actual place
group via the one-place embedding into the adeles. -/
def AtFactor (C : ∀ e, K.CompactCoordinates e) (l : K.fixedLabels) (v : K.S)
    (j : (K.P v).I) : Prop :=
  ∃ h : (K.P v).coord j = K.loc v (K.fixedDatum l),
    let P := (K.P v).rep j
    P.PreservesInner ∧ ∃ T : P.V →L[ℂ] (E.rep l.val).V, T ≠ 0 ∧
      ∀ g x, T (P.π g x) = (E.rep l.val).π (ofPlace F _ v.val
        (((C (K.fixedDatum l)).point v).symm (cast (congrArg (K.system v).H h) g))) (T x)

def SingleFactors (C : ∀ e, K.CompactCoordinates e) : Prop :=
  ∀ l : K.fixedLabels, ∀ v, ∃ j, K.AtFactor C l v j

/-- Retain all the place data, selecting the spectrum by the outside level
and choosing the new labels one place at a time. -/
def selected (C : ∀ e, K.CompactCoordinates e) (h : K.SingleFactors C) :
    Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E where
  τ := K.τ
  S := K.S
  U := K.U
  B := K.B
  system := K.system
  loc := K.loc
  source := K.source
  target := K.target
  restrictRow := K.restrictRow
  P := K.P
  R := K.R
  active := K.fixedLabels
  unramified l := l.property.choose
  label l v := (h l v).choose
  coordinate l v := (h l v).choose_spec.choose

end FamilySystem.PositiveExpansion.Localization

/-- Results used to turn local factors into comparison rows. -/
structure SelectedFactorLemmas : Prop where
  localFactors : HeckeLocalFactorsStatement.{w,i,k,z,d,a₁,b₁,c₁,y,t}
  individual : HeckeIndividualFactorsStatement.{z,c₁}
  discrete : HeckeDiscreteTensorStatement.{0,i,w,d,a₁,b₁,c₁,y,k,z}
  haar : HeckeOutsideHaarStatement
  spherical : HeckeSphericalTensorStatement.{z,c₁}
  pure : HeckePureTensorsStatement.{z,c₁}
  copy : HeckeSphericalCopyStatement.{0}

/-- One-place occurrences on all labels detected by the outside level
suffice for the comparison on the selected localization. -/
def HeckeSelectedFactorsStatement : Prop :=
  SelectedFactorLemmas.{w,i,k,z,d,a₁,b₁,c₁,y,t} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
    {E : FamilySystem.PositiveExpansion.{w,i,0,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)
    (C : ∀ e, K.CompactCoordinates e) (h : K.SingleFactors C) (central : ∀ v, (K.R v).J → Prop),
    K.CoordinateData C → K.RowData.{w,i,k,z,d,a₁,b₁,c₁,y,t} central →
    (K.selected C h).SphericalSupport →
    Nonempty ((K.selected C h).RowModels.{w,i,k,z,d,a₁,b₁,c₁,y,t} central)

end Langlands.Stabilization.Global
