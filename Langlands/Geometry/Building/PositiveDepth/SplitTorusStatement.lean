import Langlands.Geometry.Building.PositiveDepth.Definitions
import Langlands.Geometry.Building.KPSplitTorusLieFiltration

/-!
# Positive-depth quotients of a split torus

For the split torus `T = Gₘ^I` over a nonarchimedean local field `F` and its parahoric-building
data `ParahoricBuildingData.ofTorus`, `SplitTorusPositiveDepthStatement` gives the cardinalities
of `P_{x,r}/P_{x,s}` for all `0 < r ≤ s` and of the graded quotients `P_{x,r}/P_{x,r+}`, and checks
the alternatives of KP §13.5 at the pairs `(3/2, 3)` (alternative (1) only) and `(2, 4)`
(alternatives (1) and (2)).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **Positive-depth quotients of `Gₘ^I`.** Let `F` be a nonarchimedean local field with residue
field of order `q`, `I` a finite type with `d` elements, `T = Gₘ^I` the split torus over `F` and
`P = ParahoricBuildingData.ofTorus T`. For every point `x` of the apartment:

* for `0 < r ≤ s`, `P_{x,r}/P_{x,s}` has `q^((⌈s⌉ - ⌈r⌉) d)` elements;
* for every positive integer `n`, `P_{x,n}/P_{x,n+}` has `q^d` elements, and for every `r > 0`
  that is not an integer, `P_{x,r}/P_{x,r+}` has one element;
* the maximally split maximal torus of `T_K` is weakly induced;
* the pair `(3/2, 3)` satisfies alternative (1) of KP §13.5 and neither (2) nor (3), and
  `P_{x,3/2}/P_{x,3}` has `q^d` elements;
* the pair `(2, 4)` satisfies alternatives (1) and (2), and `P_{x,2}/P_{x,4}` has `q^(2d)`
  elements. -/
def SplitTorusPositiveDepthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type u) [Finite I],
    letI : IsAffineHom (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I).toGrp.X.hom :=
      isAffineHom_splitTorus_spec _ I
    let T := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I
    let P := ParahoricBuildingData.ofTorus T (IsSplitTorus.isTorus (isSplitTorus_splitTorus I))
    let q := Nat.card 𝓀[F]
    let d := Nat.card I
    ∀ x : P.Apartment,
      (∀ r s : ℝ≥0, 0 < r → r ≤ s →
        Nat.card (P.positiveDepthGroup x r ⧸
            (P.positiveDepthGroup x s).subgroupOf (P.positiveDepthGroup x r)) =
          q ^ ((⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) * d)) ∧
      (∀ n : ℕ, 0 < n →
        Nat.card (P.positiveDepthGroup x n ⧸
            (P.positiveDepthGroupPlus x n).subgroupOf (P.positiveDepthGroup x n)) = q ^ d) ∧
      (∀ r : ℝ≥0, 0 < r → (r : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) →
        Nat.card (P.positiveDepthGroup x r ⧸
            (P.positiveDepthGroupPlus x r).subgroupOf (P.positiveDepthGroup x r)) = 1) ∧
      HasWeaklyInducedMaximallySplitTorus F T.toGrp ∧
      ((3 : ℝ≥0) ≤ 2 * (3 / 2) ∧
        ¬ (∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ (3 / 2 : ℝ≥0) = r₀ + n ∧
          (3 : ℝ≥0) ≤ r₀ + 2 * n) ∧
        ¬ ((3 : ℝ≥0) ≤ 2 * (3 / 2) ∧ 2 * (3 / 2 : ℝ≥0) ≤ 3 / 2 + 1) ∧
        Nat.card (P.positiveDepthGroup x (3 / 2) ⧸
            (P.positiveDepthGroup x 3).subgroupOf (P.positiveDepthGroup x (3 / 2))) = q ^ d) ∧
      ((4 : ℝ≥0) ≤ 2 * 2 ∧
        (∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ (2 : ℝ≥0) = r₀ + n ∧
          (4 : ℝ≥0) ≤ r₀ + 2 * n) ∧
        Nat.card (P.positiveDepthGroup x 2 ⧸
            (P.positiveDepthGroup x 4).subgroupOf (P.positiveDepthGroup x 2)) = q ^ (2 * d))

end Langlands.Geometry.Building
