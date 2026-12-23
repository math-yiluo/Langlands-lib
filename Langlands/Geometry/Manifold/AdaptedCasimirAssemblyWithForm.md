# The adapted Casimir and the trace form

`Langlands.Geometry.Manifold.AdaptedCasimirAssemblyWithForm` uses the namespace
`Langlands.Geometry.Manifold.AdaptedCasimirAssembly`. It identifies the invariant
form for the [adapted Casimir construction](AdaptedCasimirAssembly.md) of
Harish-Chandra, *Two theorems on semi-simple Lie groups* (1966), proof of Lemma 33.

## Setting

`E` is a finite-dimensional real normed space (complete), `G` a group with a `C^∞` Lie group
structure modelled on `𝓘(ℝ, E)`. For a finite index type `ι`, each `v : ι` carries an `RCLike`
field `𝕜' v`, a finite index type `N' v`, and a monoid homomorphism
`φ v : G →* Matrix (N' v) (N' v) (𝕜' v)` with `C^∞` entries. `D v` denotes
`MatrixCoefficientLie.matrixDifferential 𝓘(ℝ, E) (φ v)`, the entrywise differential at `1`.

Assume the differentials are jointly injective and `θ : G → G` is a smooth
involution fixing `1` and satisfying `φ v (θ g) * (φ v g)ᴴ = 1` for all `v, g`.
Let `K ⊆ G` contain all fixed points of `θ`.

## The trace form

The real form `traceForm φ` is given by
`B X Y = ∑ v, re (trace (D v X * D v Y))`. The theorem
`exists_adapted_casimir_with_form` gives a spanning family `X` in the Lie algebra
of `G` and a set `J` of indices. Each `X j` for `j ∈ J` is the velocity at zero
of a smooth curve through `1` with values in `K`. The signed sum

`∑ i, ι(1 ⊗ X i)^2 - 2 • ∑ j ∈ J, ι(1 ⊗ X j)^2`

is central and is the Casimir of the nondegenerate complexification of `traceForm φ`,
as expressed by [`IsComplexCasimir`](../../Algebra/SignedCartanCasimirWithForm.md).
Centrality gives the conclusion of `exists_adapted_casimir`.

## Proof of `exists_adapted_casimir_with_form`

1. Applying `matrixDifferential_theta` twice gives `D v (dθ (dθ X)) = D v X` for all `v`.
   Joint injectivity gives `dθ (dθ X) = X`. Put `s = -dθ`, so `s (s X) = X`
   and `D v (s X) = (D v X)ᴴ`.
2. `Matrix.trace_mul_comm` gives symmetry of `B`. For invariance,
   `MatrixCoefficientLie.matrixDifferential_lie` turns brackets into commutators, and
   `trace (A (B C - C B)) = trace ((A B - B A) C)` by associativity and cyclicity of the trace.
3. The identity `re trace (Aᴴ Bᴴ) = re star (trace (B A)) = re trace (A B)`
   gives `B (s X) (s Y) = B X Y`.
4. `0 < B X (s X)` for `X ≠ 0`: `B X (s X) = ∑ v, re trace (D v X (D v X)ᴴ)`, a sum of nonnegative
   terms, one of which is positive because some `D v X ≠ 0` by joint injectivity.
5. `Langlands.Algebra.SignedCartanCasimir.exists_signed_casimir_with_form` gives `n`, `X`, `J`
   with the spanning and Casimir conclusions and `s (X j) = -X j`, i.e. `dθ (X j) = X j`, for
   `j ∈ J`.
6. For `j ∈ J`, `Langlands.Geometry.Manifold.InvolutionFixedCurve.exists_contMDiff_curve_fixed`
   applied to `θ` at the fixed point `1` gives a `C^∞` curve of fixed points of `θ` through `1`
   with velocity `X j`. Its values lie in `K` by hypothesis.
