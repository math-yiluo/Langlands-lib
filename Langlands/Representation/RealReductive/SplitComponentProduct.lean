import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The product `G = ⁰G × A_G` and the polynomial hull of `⁰G`

Following Wallach, *Real Reductive Groups I* (1988), 2.2.1–2.2.4 (printed pp. 48–49), and
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed. (2000), 0.3.1–0.3.2 (printed p. 5), for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with standard split component `𝔞_G = R.lieSplitComponent`,
`A_G = R.splitComponent = exp 𝔞_G` and `⁰G = R.zeroGroup`, this module defines:

* `weightSpace X n`: the eigenspace `E_n(X)` of left multiplication `L_X` on `𝔸` for the
  integer eigenvalue `n`, and `IsIntegralWeight X`: these eigenspaces span `𝔸`, so that `L_X`
  is diagonalizable with integer eigenvalues;
* `subspaceRetraction E`: a chosen linear retraction of `𝔸` onto a subspace `E`;
* `weightDeterminant X n h`: the determinant of the compression of `L_h` to `E_n(X)`, which is
  `det (L_h |_{E_n(X)})` when `h` commutes with `X`, and a polynomial function of `h ∈ 𝔸`;
* `weightCharacter X h = ∏_n det (L_h |_{E_n(X)})^n`, and `weightSquareEquation X`, the
  equation `weightCharacter X h ^ 2 = 1` with the denominators of the negative `n` cleared;
* `commutatorEquations X`: the linear equations `ℓ (h X - X h) = 0`, `ℓ ∈ Module.Dual ℝ 𝔸`;
* `characterSquareHull H X`: for a subgroup `H` of `𝔸ˣ` and a family `X`, the units of `H`
  commuting with every `X i` with `weightCharacter (X i) h ^ 2 = 1` for every `i`, and
  `characterSquareEquations E X`, the equations `E` together with the commutation equations
  and the cleared character equations;
* for a basis `b` of `𝔞_G` indexed by `Fin d`: `R.IsIntegralWeightBasis b` (every basis vector
  has integral weights), the hull `R.zeroHull b = H₀` of `⁰G` (the character-square hull of
  `R.hull` and the basis) and its equations `R.zeroHullEquations b`;

and states `SplitComponentProductStatement`: (o′) for every `†`-stable subgroup of `𝔸ˣ` cut
out by polynomial equations and every family of pairwise commuting `†`-symmetric elements with
integral weights, the character-square hull is a `†`-stable subgroup cut out by polynomial
equations that meets the exponentials of the span of the family only in `1`; (o) `𝔞_G` has an
integral weight basis, and for
every such basis the equations are polynomial and cut out `H₀`, a `†`-stable subgroup of `𝔸ˣ`
meeting `exp 𝔞_G` only in `1`; (i) under inner type, `A_G` is central and
`⁰G × A_G → G`, `(m, a) ↦ m a`, is an isomorphism of topological groups; (ii) under inner type,
`⁰G` is the inverse image of `H₀`, its image is open in `H₀` and stable under `†`.

This module does not prove the statement.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ## Integral weights and weight characters -/

section Weights

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- **The weight space** `E_n(X) = {x ∈ 𝔸 | X x = n x}`: the eigenspace of left multiplication
`L_X` on `𝔸` for the integer eigenvalue `n`. -/
abbrev weightSpace (X : 𝔸) (n : ℤ) : Submodule ℝ 𝔸 :=
  Module.End.eigenspace (LinearMap.mulLeft ℝ X) (n : ℝ)

/-- **Integral weights**: the weight spaces `E_n(X)`, `n ∈ ℤ`, span `𝔸`, that is, left
multiplication `L_X` on `𝔸` is diagonalizable with integer eigenvalues. -/
def IsIntegralWeight (X : 𝔸) : Prop :=
  ⨆ n : ℤ, weightSpace X n = ⊤

/-- **A linear retraction onto a subspace**: a linear map `π : 𝔸 → E` with `π x = x` for
`x ∈ E` (`subspaceRetraction_comp_subtype`), chosen once and for all. -/
def subspaceRetraction (E : Submodule ℝ 𝔸) : 𝔸 →ₗ[ℝ] E :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective E.subtype E.ker_subtype)

/-- The retraction restricts to the identity on `E`. -/
theorem subspaceRetraction_comp_subtype (E : Submodule ℝ 𝔸) :
    subspaceRetraction E ∘ₗ E.subtype = LinearMap.id :=
  Classical.choose_spec (LinearMap.exists_leftInverse_of_injective E.subtype E.ker_subtype)

/-- **The weight determinant** `d_n(X)(h)`: the determinant of the compression
`π ∘ L_h ∘ ι` of left multiplication by `h ∈ 𝔸` to the weight space `E_n(X)`, where `ι` is the
inclusion of `E_n(X)` and `π = subspaceRetraction (E_n(X))`. If `h` commutes with `X`, then
`L_h` preserves `E_n(X)`, the compression is the restriction `L_h |_{E_n(X)}` for every
retraction `π`, and `d_n(X)(h) = det (L_h |_{E_n(X)})`. -/
def weightDeterminant (X : 𝔸) (n : ℤ) (h : 𝔸) : ℝ :=
  LinearMap.det
    (subspaceRetraction (weightSpace X n) ∘ₗ LinearMap.mulLeft ℝ h ∘ₗ (weightSpace X n).subtype)

/-- **The weight character** `χ_X(h) = ∏_n det (L_h |_{E_n(X)})^n`, the product over the
integers `n` of the integer powers of the weight determinants. If `𝔸` is finite-dimensional,
only finitely many weight spaces are nonzero, and the determinant on a zero space is `1`, so
only finitely many factors differ from `1`. -/
def weightCharacter (X : 𝔸) (h : 𝔸) : ℝ :=
  ∏ᶠ n : ℤ, weightDeterminant X n h ^ n

/-- **The cleared character equation** of `χ_X(h)^2 = 1`:
`∏_{n > 0} d_n(X)(h)^{2n} - ∏_{n < 0} d_n(X)(h)^{-2n}`, written with the natural exponents
`2 * n.toNat` and `2 * (-n).toNat`. -/
def weightSquareEquation (X : 𝔸) (h : 𝔸) : ℝ :=
  (∏ᶠ n : ℤ, weightDeterminant X n h ^ (2 * n.toNat)) -
    ∏ᶠ n : ℤ, weightDeterminant X n h ^ (2 * (-n).toNat)

/-- **The commutation equations** with `X`: the real functions `h ↦ ℓ (h X - X h)` for the
real linear functionals `ℓ` on `𝔸`, whose common zeros are the `h` commuting with `X`. -/
def commutatorEquations (X : 𝔸) : Set (𝔸 → ℝ) :=
  Set.range fun ℓ : Module.Dual ℝ 𝔸 => fun h => ℓ (h * X - X * h)

variable {ι : Type*}

/-- **The character-square hull** `H_X` of a subgroup `H` of `𝔸ˣ` and a family `X`: the units
`u ∈ H` that commute with every `X i` and satisfy `χ_{X i}(u)^2 = 1` for every `i`. -/
def characterSquareHull (H : Subgroup 𝔸ˣ) (X : ι → 𝔸) : Set 𝔸ˣ :=
  {u | u ∈ H ∧ ∀ i, Commute (u : 𝔸) (X i) ∧ weightCharacter (X i) (u : 𝔸) ^ 2 = 1}

/-- **The equations of the character-square hull**: the equations `E` (of `H`), the commutation
equations with every `X i` and the cleared character equations `weightSquareEquation (X i)`. -/
def characterSquareEquations (E : Set (𝔸 → ℝ)) (X : ι → 𝔸) : Set (𝔸 → ℝ) :=
  E ∪ (⋃ i, commutatorEquations (X i)) ∪ Set.range fun i => weightSquareEquation (X i)

end Weights

/-! ## The hull of `⁰G` -/

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The elements `X_1, …, X_d` of `𝔸` of a basis `b` of the standard split component
`𝔞_G = R.lieSplitComponent`. -/
def splitBasisFamily {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) : Fin d → 𝔸 :=
  fun i => ((b i : R.lieAlgebra) : 𝔸)

/-- **An integral weight basis** of `𝔞_G`: a basis `X_1, …, X_d` of `R.lieSplitComponent` such
that every left multiplication `L_{X_i}` on `𝔸` is diagonalizable with integer eigenvalues. -/
def IsIntegralWeightBasis {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) : Prop :=
  ∀ i, IsIntegralWeight (R.splitBasisFamily b i)

/-- **The hull `H₀` of `⁰G`** for a basis `b` of `𝔞_G`: the character-square hull of `R.hull`
and the basis, that is, the units `h ∈ R.hull` that commute with every `X_i` and satisfy
`χ_{X_i}(h)^2 = 1` for every `i`. -/
def zeroHull {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) : Set 𝔸ˣ :=
  characterSquareHull R.hull (R.splitBasisFamily b)

/-- **The equations of `H₀`**: `R.equations`, the commutation equations with every `X_i` and the
cleared character equations `weightSquareEquation X_i`. -/
def zeroHullEquations {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) :
    Set (𝔸 → ℝ) :=
  characterSquareEquations R.equations (R.splitBasisFamily b)

end RealReductiveGroup

/-! ## The statement -/

/-- **The split-component product `G = ⁰G × A_G` and the polynomial hull of `⁰G`** (Wallach
1988, 2.2.1–2.2.4, printed pp. 48–49; Borel–Wallach 2000, 0.3.1–0.3.2, printed p. 5). For every
linear real reductive group `R : RealReductiveGroup 𝔸 G`, with `𝔞_G = R.lieSplitComponent`,
`A_G = R.splitComponent` and `⁰G = R.zeroGroup`:

* (o′) Let `H` be a subgroup of `𝔸ˣ` cut out on `𝔸ˣ` by a set `E` of polynomial functions and
  stable under `R.dagger.units`, and let `X : Fin d → 𝔸` be a family of pairwise commuting
  elements fixed by `R.dagger` with `IsIntegralWeight (X i)` for every `i`. Then the equations
  `characterSquareEquations E X` are polynomial functions on `𝔸`, their common zeros in `𝔸ˣ`
  are exactly the elements of `characterSquareHull H X`, this set contains `1`, is closed
  under products and inverses and is stable under `R.dagger.units`, and for `Y` in the real
  span of the `X i`, `exp Y ∈ characterSquareHull H X` only if `Y = 0` (`exp Y` is
  `Langlands.LinearLieGroup.expUnit 𝔸 Y` for the normed algebra structure
  `moduleNormedAlgebra 𝔸`).
* (o) `𝔞_G` has an integral weight basis (`RealReductiveGroup.IsIntegralWeightBasis`), indexed
  by `Fin d` for some `d`. For every such basis `b`, the equations `R.zeroHullEquations b` are
  polynomial functions on `𝔸`, their common zeros in `𝔸ˣ` are exactly the elements of
  `H₀ = R.zeroHull b`, `H₀` contains `1` and is closed under products and inverses, `H₀` is
  stable under `R.dagger.units`, and for `Y ∈ 𝔞_G`, `R.toUnits (R.exp Y) ∈ H₀` only if
  `Y = 0`.
* (i) If `R.IsInnerType`, then `A_G` lies in the centre of `G`, and there is an isomorphism of
  topological groups `⁰G × A_G ≃ₜ* G` whose forward map is `(m, a) ↦ m a`.
* (ii) If `R.IsInnerType`, then for every integral weight basis `b` of `𝔞_G`: `g ∈ ⁰G` if and
  only if `R.toUnits g ∈ H₀`; the image `R.toUnits '' ⁰G` is open in `H₀` (with the subspace
  topology from `𝔸ˣ`); and for `g ∈ ⁰G` there is `g' ∈ ⁰G` with
  `R.toUnits g' = R.dagger.units (R.toUnits g)`.

Parts (o′) and (o) need no hypothesis on `R`; part (i) fails without inner type. -/
def SplitComponentProductStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    -- (o′) character-square hulls of commuting `†`-symmetric integral weight families
    (∀ (E : Set (𝔸 → ℝ)) (H : Subgroup 𝔸ˣ), E ⊆ polynomialFunctions 𝔸 →
      (∀ u : 𝔸ˣ, u ∈ H ↔ ∀ p ∈ E, p (u : 𝔸) = 0) → (∀ u ∈ H, R.dagger.units u ∈ H) →
      ∀ (d : ℕ) (X : Fin d → 𝔸), (∀ i j, Commute (X i) (X j)) →
        (∀ i, R.dagger (X i) = X i) → (∀ i, IsIntegralWeight (X i)) →
        characterSquareEquations E X ⊆ polynomialFunctions 𝔸 ∧
        (∀ u : 𝔸ˣ, u ∈ characterSquareHull H X ↔
          ∀ p ∈ characterSquareEquations E X, p (u : 𝔸) = 0) ∧
        (1 : 𝔸ˣ) ∈ characterSquareHull H X ∧
        (∀ u ∈ characterSquareHull H X, ∀ v ∈ characterSquareHull H X,
          u * v ∈ characterSquareHull H X) ∧
        (∀ u ∈ characterSquareHull H X, u⁻¹ ∈ characterSquareHull H X) ∧
        (∀ u ∈ characterSquareHull H X, R.dagger.units u ∈ characterSquareHull H X) ∧
        ∀ Y ∈ Submodule.span ℝ (Set.range X),
          (letI := moduleNormedRing 𝔸
           letI := moduleNormedAlgebra 𝔸
           haveI := moduleNormedRing_completeSpace 𝔸
           LinearLieGroup.expUnit 𝔸 Y) ∈ characterSquareHull H X → Y = 0) ∧
    -- (o) the character-square hull `H₀` of `⁰G`
    ((∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ R.lieSplitComponent), R.IsIntegralWeightBasis b) ∧
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ R.lieSplitComponent), R.IsIntegralWeightBasis b →
        R.zeroHullEquations b ⊆ polynomialFunctions 𝔸 ∧
        (∀ u : 𝔸ˣ, u ∈ R.zeroHull b ↔ ∀ p ∈ R.zeroHullEquations b, p (u : 𝔸) = 0) ∧
        (1 : 𝔸ˣ) ∈ R.zeroHull b ∧
        (∀ u ∈ R.zeroHull b, ∀ v ∈ R.zeroHull b, u * v ∈ R.zeroHull b) ∧
        (∀ u ∈ R.zeroHull b, u⁻¹ ∈ R.zeroHull b) ∧
        (∀ u ∈ R.zeroHull b, R.dagger.units u ∈ R.zeroHull b) ∧
        ∀ Y ∈ R.lieSplitComponent, R.toUnits (R.exp Y) ∈ R.zeroHull b → Y = 0) ∧
    (R.IsInnerType →
      -- (i) `A_G` is central and `⁰G × A_G ≅ G`
      (R.splitComponent ≤ Subgroup.center G ∧
        ∃ e : (R.zeroGroup × R.splitComponent) ≃ₜ* G,
          ∀ x : R.zeroGroup × R.splitComponent, e x = (x.1 : G) * (x.2 : G)) ∧
      -- (ii) `⁰G` is the inverse image of `H₀`, open in `H₀` and `†`-stable
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ R.lieSplitComponent), R.IsIntegralWeightBasis b →
        (∀ g : G, g ∈ R.zeroGroup ↔ R.toUnits g ∈ R.zeroHull b) ∧
        IsOpen (Subtype.val ⁻¹' (R.toUnits '' (R.zeroGroup : Set G)) : Set (R.zeroHull b)) ∧
        ∀ g ∈ R.zeroGroup, ∃ g' ∈ R.zeroGroup,
          R.toUnits g' = R.dagger.units (R.toUnits g))

end Langlands.RealReductive
