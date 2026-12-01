import Langlands.Geometry.Building.PositiveDepth.Definitions
import Langlands.GroupScheme.GeneralLinear

/-!
# Positive-depth quotients of `GL_N` at special and chamber points

For parahoric-building data of `GL_N` over a nonarchimedean local field satisfying the apartment
axioms, `GeneralLinearPositiveDepthStatement` gives the cardinality of `P_{x,r}/P_{x,s}` in terms
of the integers and of the values at `x` of the affine roots between `r` and `s`, and evaluates
the graded quotients `P_{x,r}/P_{x,r+}` at a special point and at a point of a chamber. At depth
`1` they have `q^(N²)` elements at a special point and `q^N` elements at a point of a chamber.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **Positive-depth quotients of `GL_N`.** Let `F` be a nonarchimedean local field with residue
field of order `q`, `N` a natural number and `P` parahoric-building data of `GL_N` over `F`
satisfying the apartment axioms, with affine roots `Ψ`.

* For every point `x` and `0 < r ≤ s`, `P_{x,r}/P_{x,s}` has `q^e` elements, where
  `e = N (⌈s⌉ - ⌈r⌉) + #{ψ ∈ Ψ | r ≤ ψ(x) < s}`.
* For every point `x`, `P_{x,r}/P_{x,r+}` has `q^(N + #{ψ ∈ Ψ | ψ(x) = r})` elements if `r` is a
  positive integer, and `q^(#{ψ ∈ Ψ | ψ(x) = r})` elements if `r > 0` is not an integer.
* At a special point `x` (KP Definition 1.3.39), `P_{x,r}/P_{x,r+}` has `q^(N²)` elements if `r`
  is a positive integer and one element if `r > 0` is not an integer.
* At a point `x` of a chamber (no affine root vanishes at `x`), for every positive integer `n`,
  `P_{x,n}/P_{x,n+}` has `q^N` elements. -/
def GeneralLinearPositiveDepthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (N : ℕ)
    (P : ParahoricBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))),
    P.SatisfiesApartmentAxioms →
    let q := Nat.card 𝓀[F]
    (∀ (x : P.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s →
      Nat.card (P.positiveDepthGroup x r ⧸
          (P.positiveDepthGroup x s).subgroupOf (P.positiveDepthGroup x r)) =
        q ^ (N * (⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) +
          {ψ | ψ ∈ P.affineRoots ∧ (r : ℝ) ≤ ψ x ∧ ψ x < s}.ncard)) ∧
    (∀ (x : P.Apartment) (n : ℕ), 0 < n →
      Nat.card (P.positiveDepthGroup x n ⧸
          (P.positiveDepthGroupPlus x n).subgroupOf (P.positiveDepthGroup x n)) =
        q ^ (N + {ψ | ψ ∈ P.affineRoots ∧ ψ x = n}.ncard)) ∧
    (∀ (x : P.Apartment) (r : ℝ≥0), 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
      Nat.card (P.positiveDepthGroup x r ⧸
          (P.positiveDepthGroupPlus x r).subgroupOf (P.positiveDepthGroup x r)) =
        q ^ {ψ | ψ ∈ P.affineRoots ∧ ψ x = r}.ncard) ∧
    (∀ x : P.Apartment, AffineRootSystem.IsSpecialPoint P.affineRoots x →
      (∀ n : ℕ, 0 < n →
        Nat.card (P.positiveDepthGroup x n ⧸
            (P.positiveDepthGroupPlus x n).subgroupOf (P.positiveDepthGroup x n)) = q ^ (N ^ 2)) ∧
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
        Nat.card (P.positiveDepthGroup x r ⧸
            (P.positiveDepthGroupPlus x r).subgroupOf (P.positiveDepthGroup x r)) = 1) ∧
    (∀ x : P.Apartment, (∀ ψ ∈ P.affineRoots, ψ x ≠ 0) →
      ∀ n : ℕ, 0 < n →
        Nat.card (P.positiveDepthGroup x n ⧸
            (P.positiveDepthGroupPlus x n).subgroupOf (P.positiveDepthGroup x n)) = q ^ N)

end Langlands.Geometry.Building
