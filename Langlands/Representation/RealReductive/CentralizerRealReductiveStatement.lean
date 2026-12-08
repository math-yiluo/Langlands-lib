import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.SplitComponentProduct

/-!
# `Z_G(A)` and `M` are real reductive groups, and `P_A = MAN`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with hull `H = R.hull` and a
parabolic pair `P : ParabolicPair R` with split component `𝔞 = P.splitPart`, this module
defines the polynomial hulls of the subgroups `Z_G(A) = P.leviSubgroup` and
`M = P.zeroLeviSubgroup` (module `Langlands.Representation.RealReductive.Parabolic`):

* `P.leviHull`: the hull `Z_H(A) = {u ∈ H | u X = X u for X ∈ 𝔞}` of `Z_G(A)`, a subgroup of
  `𝔸ˣ`, with its equations `P.leviHullEquations`: the equations `R.equations` of `H` and the
  commutation equations `ℓ (u X - X u) = 0` for `X ∈ 𝔞` and real linear forms `ℓ` on `𝔸`;
* for a basis `b` of `𝔞` indexed by `Fin d`: the family `P.splitBasisFamily b` of its
  elements in `𝔸`, the condition `P.IsIntegralWeightBasis b` (every left multiplication
  `L_{X_i}` on `𝔸` is diagonalizable with integer eigenvalues), and the hull
  `P.zeroLeviHull b = H_M` of `M`, the character-square hull of `H` and the basis (the units of
  `H` commuting with every `X_i` with `χ_i(u)² = 1`), with its equations
  `P.zeroLeviHullEquations b`. These are the constructions `characterSquareHull` and
  `characterSquareEquations` of the module
  `Langlands.Representation.RealReductive.SplitComponentProduct`, for the space `𝔞` in place of
  the standard split component `𝔞_G`;

and states `CentralizerRealReductiveStatement` (Wallach 1988, 2.2.4 and 2.2.6–2.2.7, printed
pp. 49–51): (i) `Z_H(A)` is cut out in `𝔸ˣ` by polynomial equations and `†`-stable, and
`Z_G(A)` is its inverse image in `G`, with image open in `Z_H(A)` and `†`-stable; (ii) `𝔞` has
an integral weight basis, and for every one `H_M` is a `†`-stable subgroup of `𝔸ˣ` cut out by
polynomial equations, and `M` is its inverse image in `G`, with image open in `H_M` and
`†`-stable; (iii) `Z_G(A)` normalizes `N`, the product set `P_A = Z_G(A) N` is a closed subgroup
of `G` contained in the parabolic subgroup, and `(m, a, n) ↦ m a n` is a homeomorphism
`M × A × N → P_A`.

Parts (i) and (ii) give the fields of `RealReductiveGroup` for `Z_G(A)` and for `M`, with the
restriction of `R.toUnits` and the same involution. The statement needs no hypothesis on `R`.
This module does not prove the statement.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-! ## The hull of `Z_G(A)` -/

/-- **The hull `Z_H(A)` of `Z_G(A)`**: the units `u` of the hull `H = R.hull` of `R` that commute
with every element `X` of the split component `𝔞 = P.splitPart`. Commuting with `𝔞` is the same
as commuting with `A = exp 𝔞`. -/
def leviHull : Subgroup 𝔸ˣ where
  carrier := {u | u ∈ R.hull ∧ ∀ X ∈ P.splitPart, Commute (u : 𝔸) X}
  mul_mem' {u v} hu hv :=
    ⟨R.hull.mul_mem hu.1 hv.1, fun X hX => by
      rw [Units.val_mul]
      exact (hu.2 X hX).mul_left (hv.2 X hX)⟩
  one_mem' := ⟨R.hull.one_mem, fun X _ => by rw [Units.val_one]; exact Commute.one_left X⟩
  inv_mem' {u} hu := ⟨R.hull.inv_mem hu.1, fun X hX => (hu.2 X hX).units_inv_left⟩

theorem mem_leviHull {u : 𝔸ˣ} :
    u ∈ P.leviHull ↔ u ∈ R.hull ∧ ∀ X ∈ P.splitPart, Commute (u : 𝔸) X :=
  Iff.rfl

/-- **The equations of `Z_H(A)`**: the equations `R.equations` of the hull of `R` and the
commutation equations `u ↦ ℓ (u X - X u)` for every `X ∈ 𝔞` and every real linear form `ℓ` on
`𝔸` (`commutatorEquations`). -/
def leviHullEquations : Set (𝔸 → ℝ) :=
  R.equations ∪ ⋃ X : P.splitPart, commutatorEquations (X : 𝔸)

/-! ## The hull of `M` -/

/-- The elements `X_1, …, X_d` of `𝔸` of a basis `b` of the split component `𝔞 = P.splitPart`. -/
def splitBasisFamily {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) : Fin d → 𝔸 :=
  fun i => (b i : 𝔸)

/-- **An integral weight basis** of `𝔞`: a basis `X_1, …, X_d` of `P.splitPart` such that every
left multiplication `L_{X_i}` on `𝔸` is diagonalizable with integer eigenvalues
(`IsIntegralWeight`). -/
def IsIntegralWeightBasis {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) : Prop :=
  ∀ i, IsIntegralWeight (P.splitBasisFamily b i)

/-- **The hull `H_M` of `M`** for a basis `b` of `𝔞`: the character-square hull of the hull
`R.hull` of `R` and the basis, that is, the units `u ∈ R.hull` that commute with every `X_i`
(hence lie in `Z_H(A)`) and satisfy `χ_{X_i}(u)² = 1` for every `i`, where
`χ_X(u) = ∏_n det (L_u |_{E_n(X)})^n` (`weightCharacter`). -/
def zeroLeviHull {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) : Set 𝔸ˣ :=
  characterSquareHull R.hull (P.splitBasisFamily b)

/-- **The equations of `H_M`**: `R.equations`, the commutation equations with every `X_i` and
the cleared character equations `weightSquareEquation X_i`. -/
def zeroLeviHullEquations {d : ℕ} (b : Module.Basis (Fin d) ℝ P.splitPart) : Set (𝔸 → ℝ) :=
  characterSquareEquations R.equations (P.splitBasisFamily b)

end ParabolicPair

/-! ## The statement -/

/-- **`Z_G(A)` and `M` are real reductive groups, and `P_A = M A N`** (Wallach 1988, 2.2.4,
printed p. 49, and 2.2.6–2.2.7, printed pp. 50–51). For every linear real reductive group
`R : RealReductiveGroup 𝔸 G` and every parabolic pair `P : ParabolicPair R`, with
`Z = Z_G(A) = P.leviSubgroup`, `M = P.zeroLeviSubgroup`, `A = P.splitSubgroup`,
`N = P.nilradicalSubgroup`:

* (i) the equations `P.leviHullEquations` are polynomial functions on `𝔸`, and their common
  zeros in `𝔸ˣ` are exactly the elements of `Z_H(A) = P.leviHull`; `Z_H(A)` is stable under
  `R.dagger.units`; `g ∈ Z` if and only if `R.toUnits g ∈ Z_H(A)`; the image `R.toUnits '' Z`
  is open in `Z_H(A)` (with the subspace topology from `𝔸ˣ`); and for `g ∈ Z` there is
  `g' ∈ Z` with `R.toUnits g' = R.dagger.units (R.toUnits g)`;
* (ii) `𝔞` has an integral weight basis (`ParabolicPair.IsIntegralWeightBasis`), indexed by
  `Fin d` for some `d`; and for every such basis `b`, with `H_M = P.zeroLeviHull b`: the
  equations `P.zeroLeviHullEquations b` are polynomial functions on `𝔸` whose common zeros in
  `𝔸ˣ` are exactly the elements of `H_M`; `H_M` contains `1`, is closed under products and
  inverses and is stable under `R.dagger.units`; `g ∈ M` if and only if `R.toUnits g ∈ H_M`;
  the image `R.toUnits '' M` is open in `H_M`; and for `g ∈ M` there is `g' ∈ M` with
  `R.toUnits g' = R.dagger.units (R.toUnits g)`;
* (iii) `Z` normalizes `N`: `z n z⁻¹ ∈ N` for `z ∈ Z`, `n ∈ N`; the subgroup `Z ⊔ N` generated
  by `Z` and `N` is the product set `Z N`, so the product set `P_A = Z N` is a subgroup; `Z N`
  is closed in `G`; `Z ⊔ N` is contained in the parabolic subgroup `P.parabolicSubgroup`; and
  there is a homeomorphism `M × A × N ≃ₜ P_A` (subspace topologies) whose forward map is
  `(m, a, n) ↦ m a n`.

Parts (i) and (ii) supply the fields `equations_le`, `mem_hull`, `dagger_mem_hull`,
`range_le`, `isOpen_range` and `dagger_mem_range` of `RealReductiveGroup` for the groups `Z`
and `M`, realized by the restriction of `R.toUnits` with the involution `R.dagger`. -/
def CentralizerRealReductiveStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    -- (i) the hull `Z_H(A)` of `Z_G(A)`
    (P.leviHullEquations ⊆ polynomialFunctions 𝔸 ∧
      (∀ u : 𝔸ˣ, u ∈ P.leviHull ↔ ∀ p ∈ P.leviHullEquations, p (u : 𝔸) = 0) ∧
      (∀ u ∈ P.leviHull, R.dagger.units u ∈ P.leviHull) ∧
      (∀ g : G, g ∈ P.leviSubgroup ↔ R.toUnits g ∈ P.leviHull) ∧
      IsOpen (Subtype.val ⁻¹' (R.toUnits '' (P.leviSubgroup : Set G)) : Set P.leviHull) ∧
      ∀ g ∈ P.leviSubgroup, ∃ g' ∈ P.leviSubgroup,
        R.toUnits g' = R.dagger.units (R.toUnits g)) ∧
    -- (ii) the character-square hull `H_M` of `M`
    ((∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ P.splitPart), P.IsIntegralWeightBasis b) ∧
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ P.splitPart), P.IsIntegralWeightBasis b →
        P.zeroLeviHullEquations b ⊆ polynomialFunctions 𝔸 ∧
        (∀ u : 𝔸ˣ, u ∈ P.zeroLeviHull b ↔ ∀ p ∈ P.zeroLeviHullEquations b, p (u : 𝔸) = 0) ∧
        (1 : 𝔸ˣ) ∈ P.zeroLeviHull b ∧
        (∀ u ∈ P.zeroLeviHull b, ∀ v ∈ P.zeroLeviHull b, u * v ∈ P.zeroLeviHull b) ∧
        (∀ u ∈ P.zeroLeviHull b, u⁻¹ ∈ P.zeroLeviHull b) ∧
        (∀ u ∈ P.zeroLeviHull b, R.dagger.units u ∈ P.zeroLeviHull b) ∧
        (∀ g : G, g ∈ P.zeroLeviSubgroup ↔ R.toUnits g ∈ P.zeroLeviHull b) ∧
        IsOpen (Subtype.val ⁻¹' (R.toUnits '' (P.zeroLeviSubgroup : Set G)) :
          Set (P.zeroLeviHull b)) ∧
        ∀ g ∈ P.zeroLeviSubgroup, ∃ g' ∈ P.zeroLeviSubgroup,
          R.toUnits g' = R.dagger.units (R.toUnits g)) ∧
    -- (iii) `P_A = Z_G(A) N = M A N`
    ((∀ z ∈ P.leviSubgroup, ∀ n ∈ P.nilradicalSubgroup, z * n * z⁻¹ ∈ P.nilradicalSubgroup) ∧
      ((P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G) : Set G) =
        (P.leviSubgroup : Set G) * (P.nilradicalSubgroup : Set G) ∧
      IsClosed ((P.leviSubgroup : Set G) * (P.nilradicalSubgroup : Set G)) ∧
      P.leviSubgroup ⊔ P.nilradicalSubgroup ≤ P.parabolicSubgroup ∧
      ∃ e : (P.zeroLeviSubgroup × P.splitSubgroup × P.nilradicalSubgroup) ≃ₜ
          (P.leviSubgroup ⊔ P.nilradicalSubgroup : Subgroup G),
        ∀ x : P.zeroLeviSubgroup × P.splitSubgroup × P.nilradicalSubgroup,
          (e x : G) = (x.1 : G) * (x.2.1 : G) * (x.2.2 : G))

end Langlands.RealReductive
