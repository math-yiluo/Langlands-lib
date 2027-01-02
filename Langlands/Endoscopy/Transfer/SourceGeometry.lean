import Langlands.Endoscopy.Transfer.SliceTransfer
import Langlands.Endoscopy.Transfer.SliceCentralizer

/-! # Source measures and rational components in semisimple descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer QuotientIntegration Weighted.Unramified
open scoped SimultaneousTransfer.PointInstances
universe u v z w

/-- Cosets of the neutral base centralizer admitting a rational representative
in the full base centralizer which commutes with the perturbation. -/
def Slice.classComponents {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (s : Slice θ M)
    (x : rationalPoints M) : Set (LeftQuotient (rationalPoints.map s.inclusion).range) :=
  let j := rationalPoints.map s.inclusion
  (fun g => Quotient.mk _ g) ''
    {g | g ∈ (rationalTwist θ).centralizer s.point ∧ g⁻¹ * j x * g = j x}

/-- The component multiplier and the neutral Haar comparison for a source
slice with ordinary lower action. Small lower classes then give the source
measure condition on each branch with constant component count. -/
def SourceGeometryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F},
    (∀ (M : SourceSpace F) (s : Slice X.α M.G), M.α = Iso.refl M.G →
      (∀ m, X.D.ω (rationalPoints.map s.inclusion m) = M.D.ω m) →
      ∀ n : ℕ, ∃ B : SliceCoordinates X M s, B.multiplicity = n ∧
        MeasurePreserving B.e M.D.dg B.outer.dh ∧
        ∃ U : Set (rationalPoints M.G), IsOpen U ∧ 1 ∈ U ∧
          (∀ m, ∀ x ∈ U, m⁻¹ * x * m ∈ U) ∧
          ∀ x : Regular M.α, x.val ∈ U → ∀ y : Regular X.α, y.val = s.embed x.val →
            X.D.index y = Nat.card ↥(s.classComponents x.val) * M.D.index x ∧
            (ConnectedSpace s.model.Z.X.left → Nat.card ↥(s.classComponents x.val) = 1) ∧
            (Nonempty (OuterMeasures B.outer B.e (X.D.neutral y) (M.D.neutral x)) ↔
              (X.D.neutral y).dh.map Subtype.val =
                (M.D.neutral x).dh.map (fun a => rationalPoints.map s.inclusion a.val))) ∧
    ∀ {Y : StableSpace F} {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
      {A : LocalMatching X Y} {C : Parameters A S T} {t : T} (D : Chart.{u,v,z,w} C t)
      (i : D.I), (D.M i).α = Iso.refl (D.M i).G →
      (∀ m, X.D.ω (rationalPoints.map (D.src i).inclusion m) = (D.M i).D.ω m) →
      SmallSource (D.lower i) →
      (∀ᶠ p in D.filter, ∀ x : D.Rep i p,
        (X.D.neutral (D.classes p ⟨i,x⟩).val).dh.map Subtype.val =
          ((D.M i).D.neutral x.val).dh.map (fun a => rationalPoints.map (D.src i).inclusion a.val)) →
      ∀ n : ℕ, ((ConnectedSpace (D.src i).model.Z.X.left ∧ n = 1) ∨
        ∀ᶠ p in D.filter, ∀ x : D.Rep i p, Nat.card ↥((D.src i).classComponents x.val.val) = n) →
      ∃ B : SliceCoordinates X (D.M i) (D.src i), B.multiplicity = n ∧
        MeasurePreserving B.e (D.M i).D.dg B.outer.dh ∧ D.SliceMeasures i B

end Langlands.Endoscopy.Transfer.Descent
