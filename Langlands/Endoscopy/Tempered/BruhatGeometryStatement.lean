import Langlands.Representation.Whittaker.BruhatHeredityStatement
import Langlands.Endoscopy.GenericIntertwining.Models
import Mathlib.GroupTheory.DoubleCoset

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Whittaker GenericIntertwining
universe g

/-- The minimal parabolic factors as a centralizer times the unipotent
subgroup. Its double cosets have representatives that carry the
centralizer into the inducing parabolic. -/
structure BruhatCover {G : Type g} [Group G] (P U B Z : Subgroup G) (W : Set G) : Prop where
  le : B ≤ P
  factors : ∀ b : B, ∃ (z : Z) (u : U), (b : G) = z.val * u.val
  carries : ∀ n ∈ W, ∀ z : Z, n * z.val * n⁻¹ ∈ P
  finite : Finite (DoubleCoset.Quotient (B : Set G) B)
  cover : ∀ x : G, ∃ n ∈ W, DoubleCoset.mk B B n = DoubleCoset.mk B B x

/-- Build the geometry for normalized induction from the open cell and
the character test on representatives of the remaining cells. -/
def BruhatGeometryStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    (D : Parabolic G) (U B Z : Subgroup G) (W : Set G) (w : G),
    IsClosed (D.P : Set G) → IsClosed (U : Set G) →
    BruhatCover D.P U B Z W → IsOpen (Set.range (cellMap D.P U w)) →
    HasBruhatCells D.P U w ∧
    ∀ (χ : U →* ℂˣ) (V : Subgroup D.M) (ψ : V →* ℂˣ),
      Jacquet.Localization.IsLimitOfCompactSubgroups U →
      (∀ (p : D.P) (u : U), (p : G) * w = w * u →
        ∃ h : D.split.projection p ∈ V, ψ ⟨D.split.projection p, h⟩ = χ u) →
      (∀ m : V, ∃ (p : D.P) (u : U), (p : G) * w = w * u ∧ D.split.projection p = m) →
      (∀ n ∈ W, n ∉ Set.range (cellMap D.P U w) →
        ∃ u : U, χ u ≠ 1 ∧ n * (u : G) * n⁻¹ ∈ D.N) →
      HeredityGeometry D.P U D.split.projection D.half χ V ψ

end Langlands.Endoscopy.Tempered
