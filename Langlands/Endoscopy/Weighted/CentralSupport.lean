import Langlands.Endoscopy.Weighted.EquisingularComparison
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Compact support of the auxiliary average in families -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s r
variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C]

/-- A height of the lift, measured in a topological group on which the
central torus acts by a homomorphism with compact inverse images of compacts. -/
structure AuxiliaryHeight (D : Auxiliary B) (q : B.Index → C) where
  [topX : TopologicalSpace D.ordinary.X]
  action : D.ordinary.space.IsTopological
  center : D.C →* D.ordinary.G
  central : ∀ z, center z ∈ Subgroup.center D.ordinary.G
  integral : ∀ z ∈ D.measure.K, center z ∈ D.ordinary.measure.K
  Z : Type s
  [comm : CommGroup Z]
  [topZ : TopologicalSpace Z]
  [groupZ : IsTopologicalGroup Z]
  v : D.C →* Z
  proper : ∀ W : Set Z, IsCompact W → IsCompact (v ⁻¹' W)
  h : D.ordinary.X → Z
  continuous : Continuous h
  equivariant : ∀ z x, h (D.ordinary.space.left (center z) x) = v z * h x
  y : C → Z
  classes : Continuous y
  support : ∀ c τ, τ ∈ geometricAt B (classFilter q c) →
    ∀ U : Set D.ordinary.X, IsCompact U → IsClopen U → (∀ x ∈ U, h x ≠ y c) →
      D.ordinary.J D.ordinary.measure.μ (U.indicator fun _ => 1) (D.lift τ) = 0
  translate : ∀ c τ, τ ∈ geometricAt B (classFilter q c) →
    ∀ U : Set D.ordinary.X, IsCompact U → IsClopen U → ∀ z,
      D.ordinary.J D.ordinary.measure.μ (U.indicator fun _ => 1) (D.atCenter z τ) =
      D.ordinary.J D.ordinary.measure.μ
        (((D.ordinary.space.left (center z)) ⁻¹' U).indicator fun _ => 1) (D.lift τ)

attribute [instance] AuxiliaryHeight.comm AuxiliaryHeight.topZ AuxiliaryHeight.groupZ

/-- The unweighted integrand has a uniform support bound on height fibers
and is constant on each integral central coset. -/
def HeightControlStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] (D : Auxiliary B)
    (q : B.Index → C) (H : AuxiliaryHeight D q),
    ∀ c τ, τ ∈ geometricAt B (classFilter q c) → ∀ z,
      (D.ordinary.r (D.atCenter z τ) ≠ 0 → H.v z * H.y c ∈ H.h '' D.ordinary.coset) ∧
      ∀ w ∈ D.cell z, D.ordinary.r (D.atCenter w τ) = D.ordinary.r (D.atCenter z τ)

/-- One finite set of disjoint central cosets works simultaneously on
all local duals in a neighborhood of any compact set of classes. -/
def UniformCellsStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] [LocallyCompactSpace C]
    (D : Auxiliary B) (q : B.Index → C), AuxiliaryHeight D q →
    ∀ K : Set C, IsCompact K → ∃ (P : Finset D.C) (U : Set C),
      D.DisjointCells P ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ τ ∈ (⨆ c ∈ U, geometricAt B (classFilter q c)), D.Resolves P τ

/-- Both a geometric distribution and its nearby translates admit the
same coset representatives, even for support on several classes. -/
def ShiftedCellsStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] [LocallyCompactSpace C]
    (D : Auxiliary B) (q : B.Index → C), AuxiliaryHeight D q →
    ∀ (X : Type r) (L : Filter X) (b : X → OrbitalTranslation B) (σ : X → C → C),
      (∀ a, Continuous (σ a)) → (∀ a j, q ((b a).index j) = σ a (q j)) →
      (∀ c, Tendsto (fun a => σ a c) L (𝓝 c)) →
      ∀ δ ∈ geometric B (classFilter q), ∃ P : Finset D.C,
        D.DisjointCells P ∧ D.Resolves P δ ∧ ∀ᶠ a in L, D.Resolves P ((b a).onDist δ)

def CentralSupportStatement : Prop :=
  HeightControlStatement.{u,v,s} ∧ UniformCellsStatement.{u,v,s} ∧ ShiftedCellsStatement.{u,v,s,r}

end Langlands.Endoscopy.Weighted.Unramified
