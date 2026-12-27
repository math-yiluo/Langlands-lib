import Langlands.Endoscopy.Transfer.LinkedMeasures
import Langlands.Endoscopy.Transfer.CentralCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.FactorVariation

/-! # Matching rows along a subgroup of linked central translations -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances
universe u v

/-- Variation of the root and pairing terms at the identity, separately
for the trajectory of each rational match. -/
def CentralVariation {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) (H : Subgroup (centralPoints X.G × centralPoints Y.J)) : Prop :=
  ∀ (x : A.N.Pairs Y.E) (r : H → A.N.Pairs Y.E),
    (∀ h : H, (r h).val = (regular Y.φ h.val.2 x.val.1, h.val.1.val * x.val.2)) →
      Nonempty (A.A.relative.Variation r 1)

/-- Local invariance of a single row under linked central translations,
and matching of constant terms by variation along aligned cocharacters. -/
def CentralVariationStatement : Prop :=
  CentralNorm.CentralNormStatement.{u,u} → CentralizerNorm.CentralizerNormStatement.{u} →
  LinkedMeasuresStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (B : LocalMatching X Y),
    (∀ (H : Subgroup (centralPoints X.G × centralPoints Y.J)),
      (∀ h : H, CentralNorm.Linked B.N Y.E h.val.1 h.val.2) → CentralVariation B H →
      ∀ (δ : B.N.rows Y.E) (f : X.tests.Test), ∀ᶠ h : H in 𝓝 1,
        ∀ ε : B.N.rows Y.E, ε.val = regular Y.φ h.val.2 δ.val →
          (B.A.matching X.d Y.s B.reps).row ε f = (B.A.matching X.d Y.s B.reps).row δ f) ∧
    (CentralCocharacterStatement.{u,v} → MatchingStatement.{u} → ConstantTermStatement.{u,v} →
      ∀ {V : StableSpace F} (D : RelevantLevi B V) (a : CentralCocharacter.Aligned D),
        CentralVariation D.lower (a.source.point.prod a.target.point).range →
        ∀ (f : X.tests.Test) (g : Y.tests.Test), Matches B.A f g →
          Matches D.lower.A (sourceConstant D.source f) (targetConstant D.target g))

end Langlands.Endoscopy.Transfer
