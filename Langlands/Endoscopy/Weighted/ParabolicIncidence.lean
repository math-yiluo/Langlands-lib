import Langlands.Endoscopy.Weighted.OrbitalSlices
import Langlands.Endoscopy.Weighted.RadicalBound

/-! # Compactness modulo the Levi from a contracting radical -/

noncomputable section
open Filter Topology Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s e

/-- Conjugating cosets carrying some point of a specified class into `T`. -/
def parabolicIncidence {G : Type u} [Group G] {X : Type v} {Y : Type w} {C : Type s}
    (B : TwistedSpace G X) (ι : Y → X) (π : Y → C) (H : Subgroup G) (T : Set X) (U : Set C) :
    Set (U × LeftQuotient H) :=
  {z | ∃ (g : G) (y : Y), leftQuotientMap H g = z.2 ∧ π y = z.1.val ∧ B.conj g (ι y) ∈ T}

/-- The bound is uniform over a compact neighborhood in the class space. -/
def CompactIncidenceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {Y : Type w} [TopologicalSpace Y] {C : Type s} [TopologicalSpace C]
    [T2Space C] [LocallyCompactSpace C] (B : TwistedSpace G X) (ι : Y → X) (π : Y → C)
    (H N : Subgroup G) (t : G) (K : Set G) (c : C),
    B.IsTopological → Continuous π → ContractingRadical B ι N t → IsolatedRadical B ι N π c →
    (∀ m ∈ H, ∀ y, ∃ y', π y' = π y ∧ ι y' = B.conj m (ι y)) →
    IsCompact K → (∀ g : G, ∃ m ∈ H, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k) →
    ∀ T : Set X, IsCompact T → ∃ U ∈ 𝓝 c, IsCompact U ∧
      IsCompact (parabolicIncidence B ι π H T U)

/-- The properness needed for the equisingular orbital slices. -/
def SliceIncidenceStatement : Prop :=
  ∀ {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {p : A.Index → Y} {R : Ordinary A} [T2Space R.G] [LocallyCompactSpace R.G]
    [TopologicalSpace R.X] [T2Space R.X] {O : OrbitalSpace A p}
    (D : LeviSlices.{u,v,s,e} R O) (N : Subgroup R.G) (t : R.G) (c : Y),
    R.space.IsTopological → ContractingRadical R.space D.incl N t →
    IsolatedRadical R.space D.incl N O.π c →
    (∀ g : R.G, ∃ m ∈ D.M, ∃ n ∈ N, ∃ k ∈ R.measure.K, g = m * n * k) →
    ∃ U ∈ 𝓝 c, IsProperMap (fun z : D.incidence U => z.val.1)

/-- A bound for the support of the twisted unit on an individual Levi class,
allowing a different bound for each shifted class. -/
def UnitIncidenceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {M : Type w} [Group M]
    {X : Type v} [TopologicalSpace X] [T2Space X] {Y : Type s} [TopologicalSpace Y]
    {C : Type e} [TopologicalSpace C] [T2Space C] [LocallyCompactSpace C]
    (B : TwistedSpace G X) (U : TwistedUnit B) (D : TwistedSpace M Y) (ι : Y → X)
    (π : Y → C) (H N : Subgroup G) (j : M ≃* H) (t : G) (y : Y),
    B.IsTopological → Continuous π → (∀ m x, π (D.conj m x) = π x) →
    (∀ m x, ι (D.left m x) = B.left (j m).val (ι x)) →
    (∀ m x, ι (D.right x m) = B.right (ι x) (j m).val) →
    ContractingRadical B ι N t → IsolatedRadical B ι N π (π y) →
    (∀ g : G, ∃ m ∈ H, ∃ n ∈ N, ∃ k ∈ U.K, g = m * n * k) →
    ∃ T : Set (LeftQuotient H), IsCompact T ∧
      ∀ g, U.test B (B.conj g (ι y)) ≠ 0 → leftQuotientMap H g ∈ T

def ParabolicIncidenceStatement : Prop :=
  CompactIncidenceStatement.{u,v,w,s} ∧ SliceIncidenceStatement.{u,v,s,e} ∧
    UnitIncidenceStatement.{u,v,w,s,e}

end Langlands.Endoscopy.Weighted.Unramified
