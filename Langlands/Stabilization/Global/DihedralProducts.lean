import Langlands.Stabilization.Global.DihedralMultiplicity
import Langlands.Stabilization.Global.HeckeMultiplicityCopy
import Langlands.Stabilization.Global.HeckeIndividualFactors
import Langlands.Stabilization.Global.HeckeSphericalCopy

/-! # Local occurrences determining the labelling of discrete copies -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe k z

namespace Dihedral.PacketTest
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)
  (D : HeckeDiscrete X)

/-- A single local representation occurs in the chosen global copy under
insertion at its place. No outside fixed-vector condition on the map. -/
def Occurs (a : D.Parts) (v : R.places) (j : R.label v) : Prop :=
  ∃ T : (R.rep v j).V →L[ℂ] (D.copyOf a).space, T ≠ 0 ∧
    ∀ g x, T ((R.rep v j).π g x) =
      D.copyAction a (finiteSetInsertion F X.G R.places (Pi.mulSingle v g)) (T x)

/-- The Haar comparison on a single positive-volume cylinder. -/
def Calibrated : Prop :=
  (HeckeDiscrete.volume X).Calibrated R.volume
    (X.D.outsideValue R.product.K (finitePlacesIn R.places))
    (finiteSetProjection F X.G R.places) 1

end Dihedral.PacketTest

open Dihedral in
/-- The unique labelling for the product trace identity is determined by
outside visibility and individual local intertwiners. -/
def DihedralProductsStatement : Prop :=
  HeckeSphericalCopyStatement.{0} → HeckeIndividualFactorsStatement.{0,z} →
  HeckeOutsideHaarStatement → HeckeSphericalTensorStatement.{0,z} →
  HeckePureTensorsStatement.{0,z} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (t : ℝ) (c : Dihedral.Class X), D.Covers id t c →
    (∀ g, IsTraceClass (D.operator id t c g)) →
    ∀ {S : Finset (FinitePlace F)}, X.V ⊆ S → ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f),
      R.Calibrated → R.Separates → (∀ v j, (R.rep v j).PreservesInner) →
      (∀ a : D.parts id t c, D.Visible S a.val → ∀ v, ∃ j, R.Occurs D a.val v j) →
      ∃ l : D.parts id t c → Option R.Labels,
        R.CopyProducts D t c l ∧ (∀ l', R.CopyProducts D t c l' ↔ l' = l) ∧
        ∀ a, (l a = none ↔ ¬D.Visible S a.val) ∧
          ∀ b, l a = some b ↔ D.Visible S a.val ∧ ∀ v, R.Occurs D a.val v (b v)

end Langlands.Stabilization.Global
