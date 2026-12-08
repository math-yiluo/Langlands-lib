import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The Weyl discriminant and the regular and elliptic regular sets

The characteristic polynomial of `Ad g` shifted by `1` defines the coefficients `D_j(g)`.
The Weyl discriminant is the coefficient at the first index that occurs on the identity
component. Regularity is its nonvanishing, as in Wallach (1988), §2.4.4 and, in the
connected case, Knapp (1986), §V.4. Elliptic regularity adds compactness of the
centralizer in `⁰G`, the compactness condition from Harish-Chandra (1966), p. 77,
expressed on the zero group.
-/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The coefficient `D_j(g)` of `t^j` in `det((t + 1) I - Ad g)` on the Lie algebra. -/
def weylDiscriminantCoefficients (g : G) (j : ℕ) : ℝ :=
  ((R.adjoint g).toLinearMap.charpoly.comp (X + C 1)).coeff j

private theorem exists_weylDiscriminantCoefficient_ne_zero :
    ∃ j, ∃ g ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients g j ≠ 0 := by
  let adjointAtOne := (R.adjoint (1 : G)).toLinearMap
  have hmonic := adjointAtOne.charpoly_monic.comp_X_add_C (1 : ℝ)
  exact ⟨_, 1, mem_connectedComponent, hmonic.coeff_natDegree.trans_ne one_ne_zero⟩

/-- The Weyl discriminant `D_ℓ(g)`, where `ℓ` is the least index whose coefficient
is nonzero somewhere on the identity component `G⁰`. -/
def weylDiscriminant (g : G) : ℝ := by
  classical
  exact R.weylDiscriminantCoefficients g (Nat.find R.exists_weylDiscriminantCoefficient_ne_zero)

/-- An element is regular when its Weyl discriminant is nonzero. -/
def IsRegular (g : G) : Prop :=
  R.weylDiscriminant g ≠ 0

/-- The subset of `G` on which the Weyl discriminant is nonzero. -/
def regularSet : Set G := {g | R.IsRegular g}

/-- An element is elliptic regular when it is regular and its centralizer in `⁰G` is compact. -/
def IsEllipticRegular (γ : G) : Prop :=
  R.IsRegular γ ∧
    IsCompact ((Subgroup.centralizer ({γ} : Set G) ⊓ R.zeroGroup : Subgroup G) : Set G)

end Langlands.RealReductive.RealReductiveGroup
