import Langlands.GroupScheme.Reductive.UnipotentRadical
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Langlands.GroupScheme.Absolute.BorelStatement
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.Representation.RealReductive.FiniteCover
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! # Local splittings of finite central extensions, Kaplan–Szpruch §2 -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Covering.KaplanSzpruch

section Groups

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  (π : E →* G)

/-- Continuous homomorphic section over the subgroup with its subspace topology. -/
def IsLift (H : Subgroup G) (s : H →* E) : Prop :=
  Continuous s ∧ ∀ x : H, π (s x) = x.val

/-- Equivariance for the inverse image of `P`. The condition includes normalization. -/
def IsEquivariantLift (P U : Subgroup G) (s : U →* E) : Prop :=
  IsLift π U s ∧ ∀ a : E, π a ∈ P → ∀ x : U,
    ∃ y : U, y.val = π a * x.val * (π a)⁻¹ ∧ s y = a * s x * a⁻¹

/-- The lift over the radical is unique among equivariant lifts. On the conjugate pair
its transport is again the unique equivariant lift. -/
def HasCanonicalLift (P U : Subgroup G) : Prop :=
  (∃! s : U →* E, IsEquivariantLift π P U s) ∧
  ∀ a : E, let c := (MulAut.conj (π a)).toMonoidHom
    (∃! t : (U.map c) →* E, IsEquivariantLift π (P.map c) (U.map c) t) ∧
      ∀ (s : U →* E) (t : (U.map c) →* E), IsEquivariantLift π P U s →
        IsEquivariantLift π (P.map c) (U.map c) t →
        ∀ x : U, t ⟨c x, Subgroup.mem_map.mpr ⟨x, x.property, rfl⟩⟩ = a * s x * a⁻¹

/-- Equivariance on intersections and equality of the two lifted sets in Lemma 2.3.
`H` is the original domain of the section and `D` is a smaller subgroup. -/
def CompatibleOn (H : Subgroup G) (s : H →* E) (D : Subgroup G) : Prop :=
  let image := s '' {x : H | x.val ∈ D}
  ∀ a : E,
    (∀ x y : H, x.val ∈ D → y.val ∈ D → y.val = π a * x.val * (π a)⁻¹ →
      s y = a * s x * a⁻¹) ∧
    (MulAut.conj a '' image) ∩ image =
      s '' {y : H | y.val ∈ MulAut.conj (π a) '' (D : Set G) ∩ (D : Set G)}

/-- The topology and existence assertions at the beginning of §2. -/
def LocalCoverProperties : Prop :=
  RealReductive.IsFiniteCentralCover π ∧ IsCoveringMap π ∧ IsProperMap π ∧
  Langlands.Topology.IsLocallyProfinite E ∧
  (∀ (H : Subgroup G) (s : H →* E), IsLift π H s →
    IsEmbedding s ∧ (IsOpen (H : Set G) → IsOpenEmbedding s)) ∧
  ∀ V ∈ 𝓝 (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧
    (H : Set G) ⊆ V ∧ ∃ s : H →* E, IsLift π H s

end Groups

/-- The actual point images of a rational parabolic and its unipotent radical. -/
def IsParabolicPair {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (P U : Subgroup (rationalPoints G)) : Prop :=
  ∃ (Q V : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ G) (r : V ⟶ Q),
    IsParabolicSubgroup q ∧ IsUnipotentRadical r ∧
      P = (rationalPoints.map q).range ∧ U = (rationalPoints.map (r ≫ q)).range

/-- Kaplan–Szpruch §2, including Lemmas 2.2 and 2.3 in neighborhood form.
The choice of lift precedes shrinking. The same neighborhood works for all conjugators,
all smaller subgroups, and all rational parabolics. -/
def LocalSplittingsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
      (π : E →* rationalPoints G), Function.Surjective π → Continuous π → IsOpenMap π →
      (π.ker : Set E).Finite → π.ker ≤ Subgroup.center E →
      LocalCoverProperties π ∧
      (∀ P U : Subgroup (rationalPoints G), IsParabolicPair (G := G) P U →
        HasCanonicalLift π P U ∧
        ((Nat.card π.ker : F) ≠ 0 → ∀ s t : U →* E, IsLift π U s → IsLift π U t → s = t)) ∧
      ∀ (H : Subgroup (rationalPoints G)) (s : H →* E),
        IsOpen (H : Set (rationalPoints G)) → IsLift π H s →
        ∃ B : Subgroup (rationalPoints G), B ≤ H ∧ IsOpen (B : Set (rationalPoints G)) ∧
          IsCompact (B : Set (rationalPoints G)) ∧
          (∀ D ≤ B, CompatibleOn π H s D) ∧
          ∀ P U : Subgroup (rationalPoints G), IsParabolicPair (G := G) P U →
            ∀ t : U →* E, IsEquivariantLift π P U t →
              ∀ (x : H) (y : U), x.val ∈ B → x.val = y.val → s x = t y

end Langlands.Covering.KaplanSzpruch
