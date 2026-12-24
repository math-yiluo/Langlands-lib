import Langlands.Endoscopy.Transfer.CentralNorm
import Langlands.Endoscopy.Transfer.ConstantTerm

/-! # Recovering the matching equation by small central translations -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances

universe u v

/-- Each omitted strong row can be moved into `U` by arbitrarily small linked
central translations preserving the source measures and the relative factor. -/
def CentralApproach {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) (U : Set (Regular Y.φ)) : Prop :=
  ∀ p ∈ A.N.rows Y.E, p ∉ U →
    ∀ Z ∈ 𝓝 (1 : centralPoints X.G), ∀ W ∈ 𝓝 (1 : centralPoints Y.J),
      ∃ z ∈ Z, ∃ w ∈ W, regular Y.φ w p ∈ U ∧ CentralNorm.Linked A.N Y.E z w ∧
        CentralTranslation.Measures X z ∧
        ∀ x y r s : A.N.Pairs Y.E,
          y.val = (regular Y.φ w x.val.1, z.val * x.val.2) →
          s.val = (regular Y.φ w r.val.1, z.val * r.val.2) →
          A.A.relative.relative y s = A.A.relative.relative x r

/-- Matching may be tested on a set with dense interior under `CentralApproach`.
For Levi restriction this gives a criterion that uses no prior transfer in the Levi. -/
def CentralExtensionStatement : Prop :=
  MatchingStatement.{u} → CentralNorm.CentralNormStatement.{u,u} → ConstantTermStatement.{u,v} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F) (Y : StableSpace F)
    (B : LocalMatching X Y) (f : X.tests.Test) (g : Y.tests.Test),
    (∀ U : Set (Regular Y.φ), Dense (interior U) → CentralApproach B U →
      (Matches B.A f g ↔ ∀ p : B.N.rows Y.E, p.val ∈ U →
        Y.tests.orbital p.val g = (B.A.matching X.d Y.s B.reps).row p f)) ∧
    ∀ V : StableSpace F, Matches B.A f g →
      (∀ D : RelevantLevi B V,
        Dense (interior (D.target.W.commonRows B.N D.lower.N)) ∧
        (Matches D.lower.A (sourceConstant D.source f) (targetConstant D.target g) ↔
          D.hasTransfer f ∨ CentralApproach D.lower (D.target.W.commonRows B.N D.lower.N))) ∧
      (∀ (I : Type v) (s : Finset I) (D : I → RelevantLevi B V) (w : I → ℂ),
        (∀ i ∈ s, (D i).hasTransfer f ∨
          CentralApproach (D i).lower ((D i).target.W.commonRows B.N (D i).lower.N)) →
        ∀ p (hp : ∀ i ∈ s, p ∈ (D i).lower.N.rows V.E),
          V.tests.orbital p (∑ i ∈ s, w i • targetConstant (D i).target g) =
            ∑ i ∈ s.attach, w i.val * (D i.val).row f p (hp i.val i.property)) ∧
      ∀ W : TargetLevi Y V,
        (∀ p : W.W.up.regular, W.W.up.ambient p ∈ B.N.rows Y.E →
          B.N.locus Y.E (W.W.up.ambient p) = ∅) → V.tests.classOf (targetConstant W g) = 0

end Langlands.Endoscopy.Transfer
