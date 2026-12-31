import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Langlands.Endoscopy.Weighted.OuterQuotient

/-! # Restricting source tests to semisimple slices -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent

open Langlands.GroupScheme QuotientIntegration SimultaneousTransfer Weighted.Unramified
open scoped SimultaneousTransfer.PointInstances
universe u v z w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
  {A : LocalMatching X Y} {C : Parameters A S T} {t : T}

/-- The connected centralizer in ambient coordinates. The automorphisms
need only give the indicated equivariance on the slice. -/
structure SliceCoordinates (X M : SourceSpace F) (s : Slice X.α M.G) where
  H : Subgroup (rationalPoints X.G)
  e : rationalPoints M.G ≃ₜ* H
  image : ∀ m, s.embed m = (e m).val * s.point
  equivariant : ∀ m x, (rationalTwist X.α).conj (e m).val (s.embed x) =
    s.embed ((rationalTwist M.α).conj m x)
  character : ∀ m, X.D.ω (e m).val = M.D.ω m
  outer : OrbitMeasure X.D.dg H
  multiplicity : ℕ

namespace Chart
variable (D : Chart.{u,v,z,w} C t) (i : D.I)

/-- Uniform compactness of the possible outer conjugators modulo the
connected centralizer as the lower rows specialize. -/
def CompactTransport (B : SliceCoordinates X (D.M i) (D.src i)) : Prop :=
  ∀ L : Set (rationalPoints X.G), IsCompact L →
    ∃ P : Set (LeftQuotient B.H), IsCompact P ∧
      ∀ᶠ p in D.filter, ∀ (x : D.Rep i p) g,
        (rationalTwist X.α).conj g ((D.src i).embed x.val.val) ∈ L →
        leftQuotientMap B.H g ∈ P

/-- Comparison of the neutral Haar measures and of the rational component
indices on the rows in one branch. -/
def SliceMeasures (B : SliceCoordinates X (D.M i) (D.src i)) : Prop :=
  ∀ᶠ p in D.filter, ∀ x : D.Rep i p,
    let y := (D.classes p ⟨i, x⟩).val
    Nonempty (OuterMeasures B.outer B.e (X.D.neutral y) ((D.M i).D.neutral x.val)) ∧
    X.D.index y = B.multiplicity * (D.M i).D.index x.val

def SourceGeometry : Prop :=
  ∀ i, ∃ B : SliceCoordinates X (D.M i) (D.src i),
    D.CompactTransport i B ∧ D.SliceMeasures i B

end Chart

/-- One compactly supported locally constant function per branch works
simultaneously for all rational classes on a neighborhood. -/
def SliceRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
    {A : LocalMatching X Y} {C : Parameters A S T} {t : T} (D : Chart.{u,v,z,w} C t),
    D.SourceGeometry → ∀ f : X.tests.Test, ∃ h, D.Restricts f h

end Langlands.Endoscopy.Transfer.Descent
