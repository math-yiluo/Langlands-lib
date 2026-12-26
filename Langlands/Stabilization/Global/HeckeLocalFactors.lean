import Langlands.Stabilization.Global.HeckeIndividualFactors
import Langlands.Stabilization.Global.HeckeDiscreteTensor
import Langlands.Stabilization.Global.HeckeComparisonRows

/-! # Comparison rows from individual local factors -/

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

/-- Group coordinates with the topology of the place groups and the
normalization of one cylinder per global target. -/
structure CoordinateData (C : ∀ e, K.CompactCoordinates e) : Prop where
  finiteType : ∀ e : K.U, LocallyOfFiniteType (A.group e.val).X.hom
  forward : ∀ e v, Continuous ((C e).point v)
  backward : ∀ e v, Continuous ((C e).point v).symm
  calibrated : ∀ e : K.U, (E.volume e.val).Calibrated
    (fun v => (K.system v).volume (K.loc v e))
    ((A.H e.val).outsideValue (K.B.target e).K (finitePlacesIn K.S))
    (fun x v => (C e).point v (atPlace F _ v.val x)) (∏ v, (C e).scale v)

/-- Single-place occurrences on the active spectrum. The fixed vector is
allowed to be independent of all the intertwining operators. -/
structure LocalOccurrences (C : ∀ e, K.CompactCoordinates e) : Prop where
  visible : ∀ l : K.active, ∃ x, x ≠ 0 ∧
    (E.rep l.val).Fixed (K.B.target (K.activeDatum l)).outsideUnits x
  unitary : ∀ l : K.active, ∀ v, ((K.P v).rep (K.label l v)).PreservesInner
  occurs : ∀ l : K.active, (E.rep l.val).OccursSeparately (fun v => (K.P v).rep (K.label l v))
    (K.insertLabel C l)

/-- Orbital compatibility, separate existence of matching tests and the
local standard and cuspidal data. -/
structure RowData (central : ∀ v, (K.R v).J → Prop) : Prop where
  blocks : K.B.BlockRows
  twist : K.B.source.TwistPreserves
  transfer : ∀ v e f, (K.B.row v e).transfer (K.source v f) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).transfer f)
  stable : ∀ v e g, (K.B.row v e).stable (K.target v e g) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).stable g)
  separate : ∀ v e f, ∃ g, ((K.system v).row (K.loc v e)).transfer f =
    ((K.system v).row (K.loc v e)).stable g
  standards : ∀ v, (K.R v).FromStandards.{d,a₁,b₁,c₁,y,t} (central v)
  charts : ∀ v o, Nonempty ((K.R v).CuspidalChart o)

end FamilySystem.PositiveExpansion.Localization

/-- On a spherically supported expansion the individual place occurrences
suffice to construct the comparison with the specified coordinates. -/
def HeckeLocalFactorsStatement : Prop :=
  HeckeIndividualFactorsStatement.{z,c₁} →
  HeckeDiscreteTensorStatement.{0,i,w,d,a₁,b₁,c₁,y,k,z} → HeckeOutsideHaarStatement →
  HeckeSphericalTensorStatement.{z,c₁} → HeckePureTensorsStatement.{z,c₁} →
  HeckeSphericalCopyStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
    {E : FamilySystem.PositiveExpansion.{w,i,0,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)
    (C : ∀ e, K.CompactCoordinates e),
    K.SphericalSupport → K.CoordinateData C → K.LocalOccurrences C →
    K.LocalProducts C ∧ ∀ central, K.RowData.{w,i,k,z,d,a₁,b₁,c₁,y,t} central →
      ∃ R : K.RowModels.{w,i,k,z,d,a₁,b₁,c₁,y,t} central, R.tensor.C = C

end Langlands.Stabilization.Global
