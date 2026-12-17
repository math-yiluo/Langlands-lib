import Langlands.AlgebraicGeometry.EtaleRelationBaseChange
import Langlands.AlgebraicGeometry.EtaleStratumNeighborhood
import Langlands.Ngo.Hitchin.CoinvariantFiniteness
import Langlands.Ngo.Hitchin.ComponentRelations

/-!
# The two cocharacter quotient sheaves on monodromy strata

The sheaves Π′ and Π in Ngô §§5.5.2–4, with specified maps from the
constant cocharacter sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.EtaleRelationQuotient
open Langlands.Topology (FrontierStratification)

universe u v w

namespace Langlands.Ngo.Hitchin

variable {X : Scheme.{u}} {G : Type v} [Group G] {M : Type u} [AddCommGroup M]
  (ρ : Representation ℤ G M) {K : Type w} [Field K]
  (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)
  (p : X → Subgroup G × Subgroup G)

/-- Ngô's Π′, the quotient by the monodromy relations. -/
def neutralComponentSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  sheaf (neutralRelations ρ ∘ p)

/-- Ngô's Π, with the additional relations from inertia. -/
def componentSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  sheaf (componentRelations ρ W₀ ∘ p)

/-- Variation of the quotient attached to a family of subgroups `N`.
The stalk presentation includes its projection from the lattice. -/
def ComponentQuotientOnStrata (N : Subgroup G × Subgroup G → AddSubgroup M) : Prop :=
  OpenRelations (N ∘ p) ∧ Epi (projection (N ∘ p)) ∧
  Presents (N ∘ p) (projection (N ∘ p)) ∧
  (∀ (U : X.Etale) (P : Subgroup G × Subgroup G), SmallOfType p U P →
    common (N ∘ p) U = N P) ∧
  (∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : Subgroup G × Subgroup G),
    (∀ y : Y, p (f y) = P) →
    IsInverseImage f (projection (N ∘ p)) (constantProjection Y (N P))) ∧
  ∀ (L : Type u) [Field L] [IsAlgClosed L] (s : Spec (CommRingCat.of L) ⟶ X),
    let P := p (s (IsLocalRing.closedPoint L))
    (∀ m : M, (∀ g ∈ P.2, ρ g m = m) → m = 0) →
      Finite (↑((Scheme.pointSmallEtale s).sheafFiber.obj (sheaf (N ∘ p)) :
        AddCommGrpCat.{u}) : Type u)

/-- The two quotient sheaves on a monotone monodromy stratification.
The map between them is determined by the images of cocharacters. -/
def ComponentSheavesStatement : Prop :=
  ∀ (X : Scheme.{u}) (S : FrontierStratification X)
    (G : Type v) [Group G] [Finite G] (M : Type u) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Representation ℤ G M)
    (K : Type w) [Field K] [IsAlgClosed K] [CharZero K]
    (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)
    (F : S.Index → Subgroup G × Subgroup G), Monotone F →
    let p := F ∘ S.label
    ComponentQuotientOnStrata ρ p (neutralRelations ρ) ∧
    ComponentQuotientOnStrata ρ p (componentRelations ρ W₀) ∧
    ∃! q : neutralComponentSheaf ρ p ⟶ componentSheaf ρ W₀ p,
      Epi q ∧ projection (neutralRelations ρ ∘ p) ≫ q = projection (componentRelations ρ W₀ ∘ p)

end Langlands.Ngo.Hitchin
