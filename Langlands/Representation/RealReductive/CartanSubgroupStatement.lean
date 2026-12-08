import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.OrbitalIntegral

/-!
# Cartan subgroups of a linear real reductive group with connected real points

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with connected real points
(`R.IsConnectedRealPoints`), `CartanSubgroupStatement` asserts the structure theory of
Cartan subalgebras and Cartan subgroups of `⁰G = R.zeroGroup` that Harish-Chandra's
downward induction over Cartan subgroups uses (Wallach, *Real Reductive Groups I* (1988),
§2.3, printed pp. 56–59, and 2.4.4, printed p. 63; Knapp, *Representation Theory of
Semisimple Groups* (1986), §V.4, printed pp. 130–132):

* (a) every Cartan subalgebra of `𝔤` is `Ad(⁰G)`-conjugate to a θ-stable one, and there
  are finitely many `Ad(⁰G)`-conjugacy classes of Cartan subalgebras;
* (b) for θ-stable `𝔥` the Cartan subgroup `H` is abelian, `T = H ∩ K` is compact, and
  `(t, X) ↦ t exp X` is a homeomorphism from `T × (𝔞 ∩ ⁰𝔤)` onto `H`, `𝔞 = 𝔥 ∩ 𝔭`;
* (c) the regular elements of `⁰G` form an open set of full Haar measure, and a regular
  `γ` lies in exactly one Cartan subgroup, that of `𝔤^γ = {X : Ad(γ)X = X}`, which lies in
  the centralizer of `γ` in `⁰G` with finite index;
* (d) `W(⁰G, H)` is finite for every Cartan subalgebra.

The module defines the subalgebras `𝔤^γ` (`fixedSubalgebra`) and `Ad(g)𝔥`
(`conjSubalgebra`) and the compact part `T = H ∩ K` (`cartanCompactPart`) used in the
statement. It states the proposition and does not prove it.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v

section Definitions

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- **The fixed subalgebra `𝔤^g = {X ∈ 𝔤 : Ad(g)X = X}`** of `g ∈ G`, a Lie subalgebra since
`Ad(g)` is a Lie algebra automorphism (`adjoint_lie`). For regular `g` it is the Lie algebra
of the centralizer of `g`. -/
def fixedSubalgebra (g : G) : LieSubalgebra ℝ R.lieAlgebra where
  carrier := {X | R.adjoint g X = X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [map_add, hX, hY]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [map_smul, hX]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [R.adjoint_lie, hX, hY]

/-- `X ∈ 𝔤^g` if and only if `Ad(g)X = X`. -/
theorem mem_fixedSubalgebra {g : G} {X : R.lieAlgebra} :
    X ∈ R.fixedSubalgebra g ↔ R.adjoint g X = X :=
  Iff.rfl

/-- **The conjugate `Ad(g)𝔥`** of a Lie subalgebra `𝔥` of `𝔤` by `g ∈ G`: its image under
the Lie algebra automorphism `R.adjointLie g`. -/
def conjSubalgebra (g : G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ R.lieAlgebra :=
  𝔥.map (R.adjointLie g : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra)

/-- **The compact part `T = H ∩ K`** of the Cartan subgroup `H` of `𝔥`: the elements of `H`
that lie in `K = R.maximalCompact`. -/
def cartanCompactPart (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Subgroup R.zeroGroup :=
  R.cartanSubgroup 𝔥 ⊓ R.maximalCompact.subgroupOf R.zeroGroup

end RealReductiveGroup

end Definitions

/-- **Cartan subgroups of a linear real reductive group with connected real points**
(Wallach 1988, §2.3, printed pp. 56–59, 2.4.3, printed p. 62, and 2.4.4, printed p. 63;
Knapp 1986, §V.4, printed pp. 130–132). For every `R : RealReductiveGroup 𝔸 G` with
connected real points, writing `⁰G = R.zeroGroup`, `H = R.cartanSubgroup 𝔥` and
`K = R.maximalCompact`:

* (a) every Cartan subalgebra `𝔥` has an `Ad(⁰G)`-conjugate that is θ-stable, and a finite
  set of Cartan subalgebras meets every `Ad(⁰G)`-conjugacy class of Cartan subalgebras;
* (b) for θ-stable `𝔥`: `H` is commutative, `T = H ∩ K` is compact, the set
  `𝔞 ∩ ⁰𝔤 = {X ∈ 𝔥 ∩ 𝔭 : exp(tX) ∈ ⁰G for all t ∈ ℝ}` is a linear subspace `V`, and
  `(t, X) ↦ t exp X` is a homeomorphism `T × V ≃ₜ H`;
* (c) the regular elements of `⁰G` form an open set whose complement is null for every
  Haar measure on `⁰G`; for regular `γ ∈ ⁰G` the fixed subalgebra `𝔤^γ` is a Cartan
  subalgebra, `γ` lies in its Cartan subgroup `H_γ`, every Cartan subgroup containing `γ`
  equals `H_γ`, and `H_γ` lies in the centralizer `Z_{⁰G}(γ)` with finite index;
* (d) `W(⁰G, H)` is finite for every Cartan subalgebra `𝔥`. -/
def CartanSubgroupStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
      -- (a) conjugacy to θ-stable Cartan subalgebras, finitely many classes
      ((∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
          ∃ g : R.zeroGroup, R.IsThetaStableCartan (R.conjSubalgebra (g : G) 𝔥)) ∧
        ∃ S : Finset (LieSubalgebra ℝ R.lieAlgebra),
          (∀ 𝔥 ∈ S, R.IsCartanSubalgebra 𝔥) ∧
          ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
            ∃ 𝔥' ∈ S, ∃ g : R.zeroGroup, R.conjSubalgebra (g : G) 𝔥 = 𝔥') ∧
      -- (b) structure of θ-stable Cartan subgroups
      (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
        (∀ x ∈ R.cartanSubgroup 𝔥, ∀ y ∈ R.cartanSubgroup 𝔥, x * y = y * x) ∧
        IsCompact (R.cartanCompactPart 𝔥 : Set R.zeroGroup) ∧
        ∃ V : Submodule ℝ R.lieAlgebra,
          (V : Set R.lieAlgebra) =
            {X | X ∈ 𝔥 ∧ X ∈ R.pSpace ∧ ∀ t : ℝ, R.exp (t • X) ∈ R.zeroGroup} ∧
          ∃ e : R.cartanCompactPart 𝔥 × V ≃ₜ R.cartanSubgroup 𝔥,
            ∀ (t : R.cartanCompactPart 𝔥) (X : V),
              (((e (t, X) : R.zeroGroup)) : G) = ((t : R.zeroGroup) : G) * R.exp X) ∧
      -- (c) the regular set and the Cartan subgroup of a regular element
      (IsOpen {γ : R.zeroGroup | R.IsRegular (γ : G)} ∧
        (∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure → ∀ᵐ γ : R.zeroGroup ∂μ, R.IsRegular (γ : G)) ∧
        ∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
          R.IsCartanSubalgebra (R.fixedSubalgebra (γ : G)) ∧
          γ ∈ R.cartanSubgroup (R.fixedSubalgebra (γ : G)) ∧
          (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
            γ ∈ R.cartanSubgroup 𝔥 →
              R.cartanSubgroup 𝔥 = R.cartanSubgroup (R.fixedSubalgebra (γ : G))) ∧
          R.cartanSubgroup (R.fixedSubalgebra (γ : G)) ≤ Subgroup.centralizer {γ} ∧
          (R.cartanSubgroup (R.fixedSubalgebra (γ : G))).relIndex
            (Subgroup.centralizer {γ}) ≠ 0) ∧
      -- (d) finiteness of the Weyl groups
      (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
        Finite (R.cartanWeylGroup 𝔥))

end Langlands.RealReductive
