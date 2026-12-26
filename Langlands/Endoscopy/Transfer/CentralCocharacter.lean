import Langlands.Endoscopy.Transfer.CentralExtension
import Langlands.Endoscopy.SimultaneousTransfer.LeviForward

/-! # Linked central cocharacters for Levi restriction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances

universe u v
namespace CentralCocharacter

section
variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M}

/-- An invariant rational cocharacter in the centre of the Levi whose ambient
centralizer is precisely the embedded Levi. -/
structure Direction (L : LeviCoordinates α β) where
  χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M
  central : IsCentral χ
  invariant : χ ≫ β.hom = χ
  defines : (Dynamic.centralizer (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy (L.levi ≫ L.incl)

/-- Evaluation in the scheme-theoretic centre. -/
def Direction.point {L : LeviCoordinates α β} (d : Direction L) :
    rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp →* centralPoints M :=
  (rationalPoints.map d.χ).codRestrict _ (fun t => d.central _ t)
end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y V : StableSpace F}
  {B : LocalMatching X Y}

/-- Compatibility of geometric norm parameters under inclusion, together
with a simultaneous translation in the two centres above the lower norm. -/
structure Aligned (D : RelevantLevi B V) where
  forward : LeviMatching.Forward D.source.L D.target.W.down B.N D.lower.N
  source : Direction D.source.L
  target : Direction D.target.W.up
  linked : ∀ t, CentralNorm.Linked D.lower.N V.E (source.point t) (target.point t)

variable {D : RelevantLevi B V}

/-- Only translations sufficiently close to the identity in the product of
centres have to preserve measures and the relative factor. -/
def Aligned.Preserves (a : Aligned D) : Prop :=
  ∀ᶠ t in comap (a.source.point.prod a.target.point) (𝓝 1),
    CentralTranslation.Measures D.M (a.source.point t) ∧
    ∀ x y r s : D.lower.N.Pairs V.E,
      y.val = (regular V.φ (a.target.point t) x.val.1, (a.source.point t).val * x.val.2) →
      s.val = (regular V.φ (a.target.point t) r.val.1, (a.source.point t).val * r.val.2) →
      D.lower.A.relative.relative y s = D.lower.A.relative.relative x r
end CentralCocharacter

/-- All but finitely many parameters give common rows. Local invariance in
the two centres then suffices to extend the constant-term identity. -/
def CentralCocharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y V : StableSpace F}
    {B : LocalMatching X Y} (D : RelevantLevi B V) (a : CentralCocharacter.Aligned D),
    (∀ p ∈ D.lower.N.rows V.E, ∀ᶠ t in cofinite,
      regular V.φ (a.target.point t) p ∈ D.target.W.commonRows B.N D.lower.N) ∧
    (a.Preserves → CentralApproach D.lower (D.target.W.commonRows B.N D.lower.N) ∧
      (CentralExtensionStatement.{u,v} → MatchingStatement.{u} →
        CentralNorm.CentralNormStatement.{u,u} → ConstantTermStatement.{u,v} →
        ∀ (f : X.tests.Test) (g : Y.tests.Test), Matches B.A f g →
          Matches D.lower.A (sourceConstant D.source f) (targetConstant D.target g)))

end Langlands.Endoscopy.Transfer
