# The Lie algebra of a similitude group

The module `Langlands.Shimura.Unitary.SimilitudeLieAlgebra` defines the Lie algebra of the
similitude group of an algebra with involution, in its algebra coordinate, together with its
adjoint action and the differential of the multiplier. It is written for an arbitrary algebra
involution; the subalgebra it defines is the full Lie algebra of the similitude group when the
scalar map `S → B` is injective, which covers the real points of Kottwitz's group of unitary
similitudes (see below).

## Setting

`S` is a commutative ring, `B` an `S`-algebra and `τ : AlgebraInvolution S B` an `S`-linear
anti-automorphism of order two. The Library's similitude group is

```text
τ.similitudes = {(x, c) ∈ Bˣ × Sˣ : x τ(x) = c · 1}
```

(`AlgebraInvolution.similitudes`, module `Langlands.Shimura.Unitary.Similitude`). For an
involution `σ` of an `R`-algebra `A` and a commutative `R`-algebra `S`, the Library's group of
`S`-points is `σ.Points S = (σ.baseChange S).similitudes`, with `B = S ⊗_R A`
(module `Langlands.Shimura.Unitary.Adelic`). When `σ` is the involution of a central simple
algebra `D` over a CM field and `R = ℚ`, `σ.Points S` is Kottwitz's group
`G(S) = {x ∈ D ⊗_ℚ S : x x* ∈ S^×}` (Kottwitz 1992, §1, printed p. 654), the point `(x, c)`
recording the multiplier `c = x x*` with `x`.

## Definitions

- `AlgebraInvolution.similitudeLieAlgebra τ : LieSubalgebra S B` is

  ```text
  𝔤 = {X ∈ B : X + τ(X) = c · 1 for some c ∈ S}
  ```

  with the commutator bracket `⁅X, Y⁆ = X Y - Y X` (the Lie ring structure
  `LieRing.ofAssociativeRing` of `B`, used as a local instance). The tangent space at `(1, 1)`
  of the equation `x τ(x) = c` consists of the pairs `(X, c) ∈ B × S` with
  `X + τ(X) = c · 1`: substituting `x = 1 + εX`, `c = 1 + εc` with `ε² = 0` gives
  `X + τ(X) = c · 1`. The set `𝔤` is the image of this tangent space under the projection
  `(X, c) ↦ X`. The projection has kernel `{(0, c) : c · 1 = 0}`; when `S → B` is injective the
  kernel is zero, `c` is determined by `X`, and the projection identifies the tangent space
  with `𝔤` (for arbitrary `S`-algebras this fails: for `S = ℝ × ℝ` acting on `B = ℝ` through
  the first factor and `τ` the identity, `(0, (0, 1))` is a nonzero tangent vector with zero
  projection). For the real points of Kottwitz's group, `S = ℝ`, `B = ℝ ⊗_ℚ D` and
  `ℝ → ℝ ⊗_ℚ D` is injective because `D ≠ 0`, so
  `𝔤 = Lie G(ℝ) = {X ∈ D ⊗_ℚ ℝ : X + X* ∈ ℝ · 1}`.
  Closure under the bracket is `commutator_add_apply`: if `X + τ(X) = c` and `Y + τ(Y) = d`,
  then `τ(X) = c - X`, `τ(Y) = d - Y`, and `⁅X, Y⁆ + τ(⁅X, Y⁆) = 0` because the scalars are
  central.
- `AlgebraInvolution.similitudeAdjoint τ : τ.similitudes →* Module.End S τ.similitudeLieAlgebra`
  is the adjoint action `Ad(g) X = g X g⁻¹`. It preserves `𝔤` because
  `τ(g X g⁻¹) = g τ(X) g⁻¹` for a similitude `g` (`apply_conj_of_mem_similitudes`, from
  `τ(g) = c g⁻¹` and `τ(g⁻¹) = c⁻¹ g`, `apply_of_mem_similitudes` and
  `apply_inv_of_mem_similitudes`). `similitudeAdjoint_lie` proves that each `Ad(g)` is a Lie
  algebra automorphism: `Ad(g) ⁅X, Y⁆ = ⁅Ad(g) X, Ad(g) Y⁆`. (The action is recorded as a
  monoid homomorphism into linear endomorphisms together with this bracket identity.)
- `AlgebraInvolution.lieScalar hX` chooses a scalar `c` with `X + τ(X) = c · 1` for `X ∈ 𝔤`
  (`add_apply_eq_lieScalar`); when `S → B` is injective the scalar is unique
  (`similitudeLieAlgebra_scalar_unique`), and `AlgebraInvolution.lieMultiplier τ hS : 𝔤 →ₗ[S] S`
  is the resulting linear map, the differential of the multiplier `(x, c) ↦ c`
  (`add_apply_eq_lieMultiplier`, `lieMultiplier_eq`). It vanishes on brackets
  (`lieMultiplier_lie`).
- `AlgebraInvolution.pointsAdjoint σ S` is the adjoint action of `σ.Points S` on
  `(σ.baseChange S).similitudeLieAlgebra ⊆ S ⊗_R A`.

## Provenance

The group is Kottwitz's (Kottwitz 1992, §1, printed p. 654). The description of its real Lie
algebra as `{X : X + X* ∈ ℝ}` is the differential of the defining equation `x x* = c`, as
computed above, using that `ℝ → D ⊗_ℚ ℝ` is injective; the adjoint action is conjugation in the
algebra. The module asserts no result from the
literature beyond these elementary computations, all of which it proves.
