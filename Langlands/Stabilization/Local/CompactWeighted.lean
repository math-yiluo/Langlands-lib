import Langlands.Stabilization.Local.CompactTheta

/-! # Compact variant of weighted orbital integrals, MW VIII.1.9 -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer

universe u v w t r s z

/-- The saturation `Ω^M = {m • y | m ∈ M, y ∈ Ω}` of a subset under a group action.
For the conjugation action of `M(F)` on `M̃(F)` this is the set `Ω^M` of VIII.1.9. -/
def saturation (M : Type r) {X : Type s} [Group M] [MulAction M X] (Ω : Set X) : Set X :=
  {x | ∃ m : M, ∃ y ∈ Ω, x = m • y}

/-- A family of forms `F γ`, indexed by distributions `γ` with supports `supp γ ⊆ X`,
is compactly supported in the sense of VIII.1.9(2): for every input `e` there is a
compact `Ω ⊆ X` with `F γ e = 0` for every `γ` whose support misses `Ω^M`. -/
def SupportedOnCompact (M : Type r) {X : Type s} [Group M] [MulAction M X]
    [TopologicalSpace X] {Γ : Type z} (supp : Γ → Set X) {E : Type t} (F : Γ → E → ℂ) :
    Prop :=
  ∀ e, ∃ Ω : Set X, IsCompact Ω ∧ ∀ γ, Disjoint (supp γ) (saturation M Ω) → F γ e = 0

namespace CompactSystem

/-- VIII.1.9(2). If, for every `γ`, the row `cI γ` satisfies the defining recursion (1)
with the weighted orbital integrals `J γ G`, and each `J γ G` is compactly supported in
`γ`, then so is each `cI γ G` on compact orbital classes. -/
def SupportStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}} (C : CompactSystem A)
    (M : Type r) {X : Type s} [Group M] [MulAction M X] [TopologicalSpace X]
    {Γ : Type z} (supp : Γ → Set X)
    (J : Γ → ∀ G, (A G).Test →ₗ[ℂ] ℂ) (cI : Γ → Row A ℂ),
    (∀ γ, C.Recursion (J γ) (cI γ)) →
    (∀ G, SupportedOnCompact M supp fun γ (f : (A G).Test) => J γ G f) →
    ∀ G, SupportedOnCompact M supp fun γ (x : (A G).Q) => cI γ G x

/-- VIII.1.9(3). Let `cI` satisfy the recursion (1) for `J`. Let `φ L G` be the ordinary
maps into the almost compact quotients `V L`, zero off the order relation, `θ L` the
compact theta rows of VIII.1.5(1) for the bottom Levi `L`, and `I L` the invariant
distributions on `V L`, defined by `J G f = ∑_{L ≤ G} I L (φ L G f)`. Then
`cI G x = ∑_{L ≤ G} I L (θ L G x)` for every compact orbital class `x`. -/
def LinkStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}} (C : CompactSystem A)
    (J : ∀ G, (A G).Test →ₗ[ℂ] ℂ) (cI : Row A ℂ), C.Recursion J cI →
    ∀ {V : ι → Type t} [∀ L, AddCommGroup (V L)] [∀ L, Module ℂ (V L)]
      (φ : ∀ L G, (A G).Test →ₗ[ℂ] V L), (∀ L G, ¬ L ≤ G → φ L G = 0) →
    ∀ θ : ∀ L, Row A (V L), (∀ L, C.Recursion (φ L) (θ L)) →
    ∀ I : ∀ L, V L →ₗ[ℂ] ℂ,
      (∀ G f, J G f = ∑ L ∈ univ.filter (· ≤ G), I L (φ L G f)) →
    ∀ G x, cI G x = ∑ L ∈ univ.filter (· ≤ G), I L (θ L G x)

/-- MW VIII.1.9(2) and (3) for the compact variant of weighted orbital integrals. -/
def CompactWeightedStatement : Prop :=
  SupportStatement.{u,v,w,r,s,z} ∧ LinkStatement.{u,v,w,t}

end CompactSystem
end Langlands.Stabilization.Local
