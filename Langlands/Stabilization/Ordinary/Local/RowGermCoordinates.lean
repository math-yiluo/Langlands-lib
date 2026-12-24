import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Diagonal germ coordinates for regular rows in a subspace of distributions -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- Coordinates of a distribution in a basis of a subspace. The zero extension
fixes values away from the locus where membership is known. -/
noncomputable def rowGermCoord {M : Type u} [AddCommGroup M] [Module ℂ M]
    {L : Submodule ℂ M} {J : Type w} (b : Module.Basis J ℂ L) (x : M) (j : J) : ℂ := by
  classical
  exact if h : x ∈ L then b.repr ⟨x, h⟩ j else 0

/-- Linear interpolation, recovery on a filter of regular indices, and
independence of the diagonal coefficients for every finite basis. -/
def RowDiagonalLaw (A : Tests.{u,v}) (P : Filter A.Index) (L : Submodule ℂ (Dist A))
    (r : A.Index → Dist A) (g : Dist A →ₗ[ℂ] Dist A) : Prop :=
  ∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ L),
    let k := fun i => rowGermCoord b (g (r i))
    (∃ t : (J → ℂ) →ₗ[ℂ] A.Test, ∀ c : J → ℂ,
      (∀ j, (b j).val (A.classOf (t c)) = c j) ∧
      ∀ᶠ i in P, r i (A.classOf (t c)) = ∑ j, k i j * c j) ∧
    (∀ (c : J → ℂ) (f : A.Q), (∀ᶠ i in P, r i f = ∑ j, k i j * c j) ↔
      ∀ j, (b j).val f = c j) ∧
    ∀ c d : J → ℂ, (∀ᶠ i in P, ∑ j, k i j * c j = ∑ j, k i j * d j) ↔ c = d

/-- A row family giving eventual evaluation and detecting subspace inclusions
has the diagonal laws. For nested distribution spaces one can change from
the smaller basis to coordinates in the larger one on the same filter. -/
def RowGermCoordinatesStatement : Prop :=
  ∀ (A : Tests.{u,v}) (P : Filter A.Index) (L : Submodule ℂ (Dist A))
    (r : A.Index → Dist A) (g : Dist A →ₗ[ℂ] Dist A),
    (∀ f : A.Q, ∀ᶠ i in P, g (r i) f = r i f) →
    (∀ N : Submodule ℂ (Dist A), L ≤ N ↔ ∀ᶠ i in P, g (r i) ∈ N) →
    RowDiagonalLaw.{u,v,w} A P L r g ∧
    ∀ (U : Submodule ℂ (Dist A)), L ≤ U → ∀ (J : Type w) [Fintype J]
      (b : Module.Basis J ℂ L) (K : Type z) (a : Module.Basis K ℂ U),
      ∀ᶠ i in P, ∀ k, rowGermCoord a (g (r i)) k =
        ∑ j, rowGermCoord b (g (r i)) j * rowGermCoord a (b j).val k

end Langlands.Stabilization.Ordinary.Local
