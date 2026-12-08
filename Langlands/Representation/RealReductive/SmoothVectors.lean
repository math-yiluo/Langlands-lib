import Langlands.Representation.RealReductive.LieAlgebra
import Langlands.Representation.RealReductive.Representation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Lie derivatives and smooth vectors of Fréchet representations

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` and a Fréchet representation
`π : FrechetRepresentation G`, this module defines the derivative of `π` along `X ∈ 𝔤` as the
limit of the difference quotients `t⁻¹ (π(exp tX)v - v)` as `t → 0` (Knapp 1986, §III.3,
(3.8b), printed p. 52), its iterates along words in `𝔤`, the space of smooth vectors (the
vectors all of whose iterated derivatives exist and have continuous orbit maps), and continuity
of a linear form on the smooth vectors for the seminorms `v ↦ p(dπ(X₁ ⋯ Xₖ)v)` with `p` a
continuous seminorm of the carrier (Borel–Wallach 2000, 0.2.3, printed p. 3). It also regards a
Hilbert representation as a Fréchet representation on the same space.

Mathlib's `ContMDiff` and `mfderiv` need a normed target, so the normed-carrier definitions
`Langlands.Archimedean.smoothVectors`, `lieDerivative` and `iteratedLieDerivative` do not apply
to Fréchet carriers; the definitions here use only the topology and the module structure.
-/

noncomputable section

open Filter Topology

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

section Frechet

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

/-- `w` is the derivative `dπ(X)v` (Knapp 1986, (3.8b)): the difference quotients
`t⁻¹ • (π(exp (t • X)) v - v)` tend to `w` as `t → 0` with `t ≠ 0`. The real scalar acts on
`π.Space` by restriction of scalars from `ℂ`. -/
def HasLieDerivativeFrechet (X : R.lieAlgebra) (v w : π.Space) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (π.action (R.exp (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w)

/-- The derivative `dπ(X)v`: the limit, by `limUnder`, of the difference quotients
`t⁻¹ • (π(exp (t • X)) v - v)` as `t → 0` with `t ≠ 0`. It is the limit whenever
`HasLieDerivativeFrechet R π X v w` holds for some `w`
(`HasLieDerivativeFrechet.lieDerivativeFrechet_eq`), and carries no information otherwise. -/
def lieDerivativeFrechet (X : R.lieAlgebra) (v : π.Space) : π.Space :=
  limUnder (𝓝[≠] (0 : ℝ)) fun t : ℝ => t⁻¹ • (π.action (R.exp (t • X)) v - v)

/-- The iterated derivative `dπ(X₁)(dπ(X₂)(⋯ dπ(Xₖ)v))` of the word `[X₁, …, Xₖ]`, in the
order of `Langlands.Archimedean.iteratedLieDerivative`. The empty word gives `v`. -/
def iteratedLieDerivativeFrechet : List R.lieAlgebra → π.Space → π.Space
  | [] => fun v => v
  | X :: Xs => fun v => lieDerivativeFrechet R π X (iteratedLieDerivativeFrechet Xs v)

@[simp]
theorem iteratedLieDerivativeFrechet_nil (v : π.Space) :
    iteratedLieDerivativeFrechet R π [] v = v :=
  rfl

@[simp]
theorem iteratedLieDerivativeFrechet_cons (X : R.lieAlgebra) (Xs : List R.lieAlgebra)
    (v : π.Space) :
    iteratedLieDerivativeFrechet R π (X :: Xs) v =
      lieDerivativeFrechet R π X (iteratedLieDerivativeFrechet R π Xs v) :=
  rfl

variable {R π} in
/-- The derivative is unique where it exists, as `π.Space` is Hausdorff and the punctured
neighbourhoods of `0` in `ℝ` form a proper filter. -/
theorem HasLieDerivativeFrechet.lieDerivativeFrechet_eq {X : R.lieAlgebra} {v w : π.Space}
    (h : HasLieDerivativeFrechet R π X v w) : lieDerivativeFrechet R π X v = w :=
  h.limUnder_eq

/-- The smooth vectors `V^∞` of `π`: the `v` such that, for every word `Xs` and every `X`, the
derivative along `X` of `dπ(Xs)v` exists and equals `dπ(X :: Xs)v`, and the orbit map
`g ↦ π(g)(dπ(Xs)v)` is continuous. It is a complex subspace. -/
def smoothVectorsFrechet : Submodule ℂ π.Space where
  carrier := {v | ∀ Xs : List R.lieAlgebra,
    (∀ X : R.lieAlgebra, HasLieDerivativeFrechet R π X (iteratedLieDerivativeFrechet R π Xs v)
      (iteratedLieDerivativeFrechet R π (X :: Xs) v)) ∧
    Continuous fun g : G => π.action g (iteratedLieDerivativeFrechet R π Xs v)}
  zero_mem' := by
    -- The difference quotients of `0` vanish, so every iterated derivative of `0` is `0`.
    have h0 : ∀ X : R.lieAlgebra, HasLieDerivativeFrechet R π X 0 0 := by
      intro X
      unfold HasLieDerivativeFrechet
      simp only [map_zero, sub_self, smul_zero]
      exact tendsto_const_nhds
    have hD : ∀ Xs : List R.lieAlgebra, iteratedLieDerivativeFrechet R π Xs 0 = 0 := by
      intro Xs
      induction Xs with
      | nil => rfl
      | cons X Xs ih =>
        rw [iteratedLieDerivativeFrechet_cons, ih]
        exact (h0 X).lieDerivativeFrechet_eq
    intro Xs
    simp only [hD]
    refine ⟨h0, ?_⟩
    simp only [map_zero]
    exact continuous_const
  add_mem' {v w} hv hw := by
    -- Difference quotients are additive, so by uniqueness of limits the iterated derivatives
    -- of `v + w` are the sums of those of `v` and `w`.
    have hadd : ∀ (X : R.lieAlgebra) (a a' b b' : π.Space), HasLieDerivativeFrechet R π X a a' →
        HasLieDerivativeFrechet R π X b b' → HasLieDerivativeFrechet R π X (a + b) (a' + b') := by
      intro X a a' b b' ha hb
      refine (ha.add hb).congr fun t => ?_
      rw [map_add, add_sub_add_comm, smul_add]
    have hD : ∀ Xs : List R.lieAlgebra, iteratedLieDerivativeFrechet R π Xs (v + w) =
        iteratedLieDerivativeFrechet R π Xs v + iteratedLieDerivativeFrechet R π Xs w := by
      intro Xs
      induction Xs with
      | nil => rfl
      | cons X Xs ih =>
        rw [iteratedLieDerivativeFrechet_cons, ih]
        exact (hadd X _ _ _ _ ((hv Xs).1 X) ((hw Xs).1 X)).lieDerivativeFrechet_eq
    intro Xs
    refine ⟨fun X => ?_, ?_⟩
    · rw [hD, hD]
      exact hadd X _ _ _ _ ((hv Xs).1 X) ((hw Xs).1 X)
    · simp only [hD, map_add]
      exact (hv Xs).2.add (hw Xs).2
  smul_mem' c v hv := by
    -- The complex scalar commutes with the real scalar `t⁻¹`, which acts through `ℂ`.
    have hsmul : ∀ (X : R.lieAlgebra) (a a' : π.Space), HasLieDerivativeFrechet R π X a a' →
        HasLieDerivativeFrechet R π X (c • a) (c • a') := by
      intro X a a' ha
      refine (ha.const_smul c).congr fun t => ?_
      rw [map_smul, ← smul_sub]
      generalize π.action (R.exp (t • X)) a - a = x
      change c • ((t⁻¹ : ℝ) : ℂ) • x = ((t⁻¹ : ℝ) : ℂ) • c • x
      rw [smul_smul, smul_smul, mul_comm]
    have hD : ∀ Xs : List R.lieAlgebra, iteratedLieDerivativeFrechet R π Xs (c • v) =
        c • iteratedLieDerivativeFrechet R π Xs v := by
      intro Xs
      induction Xs with
      | nil => rfl
      | cons X Xs ih =>
        rw [iteratedLieDerivativeFrechet_cons, ih]
        exact (hsmul X _ _ ((hv Xs).1 X)).lieDerivativeFrechet_eq
    intro Xs
    refine ⟨fun X => ?_, ?_⟩
    · rw [hD, hD]
      exact hsmul X _ _ ((hv Xs).1 X)
    · simp only [hD, map_smul]
      exact (hv Xs).2.const_smul c

/-- Membership in `smoothVectorsFrechet R π`, unfolded. -/
theorem mem_smoothVectorsFrechet_iff (v : π.Space) :
    v ∈ smoothVectorsFrechet R π ↔ ∀ Xs : List R.lieAlgebra,
      (∀ X : R.lieAlgebra, HasLieDerivativeFrechet R π X (iteratedLieDerivativeFrechet R π Xs v)
        (iteratedLieDerivativeFrechet R π (X :: Xs) v)) ∧
      Continuous fun g : G => π.action g (iteratedLieDerivativeFrechet R π Xs v) :=
  Iff.rfl

/-- Continuity of a linear form on the smooth vectors for the `C^∞` topology (Borel–Wallach
2000, 0.2.3): a bound `‖ℓ v‖ ≤ C * ∑ Xs ∈ S, p (dπ(Xs)v)` by one continuous seminorm `p` of
`π.Space` evaluated on the iterated derivatives along a finite set `S` of words. This is the
form of `Langlands.Archimedean.IsContinuousOnSmoothVectors`, with `p` in place of the norm. -/
def IsContinuousOnSmoothVectorsFrechet (ℓ : smoothVectorsFrechet R π →ₗ[ℂ] ℂ) : Prop :=
  ∃ p : Seminorm ℂ π.Space, Continuous p ∧
    ∃ (S : Finset (List R.lieAlgebra)) (C : ℝ), ∀ v : smoothVectorsFrechet R π,
      ‖ℓ v‖ ≤ C * ∑ Xs ∈ S, p (iteratedLieDerivativeFrechet R π Xs v)

end Frechet

namespace HilbertRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A Hilbert representation regarded as a Fréchet representation: the same space, with the
uniformity of its norm, and the same action. A Hilbert space is complete, Hausdorff, first
countable and locally convex (`NormedSpace.toLocallyConvexSpace`), and the joint continuity of
the action is the same condition. -/
def toFrechet (π : HilbertRepresentation.{u, v} G) : FrechetRepresentation.{u, v} G where
  Space := π.Space
  locallyConvexSpace := NormedSpace.toLocallyConvexSpace
  action := π.action
  continuous_action := π.continuous_action

end HilbertRepresentation

end Langlands.RealReductive
