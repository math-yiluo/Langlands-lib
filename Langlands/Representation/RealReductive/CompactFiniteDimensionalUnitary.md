# Unitary models of finite-dimensional representations of compact groups

`Langlands.RealReductive.exists_unitary_hilbertRepresentation_of_compact` proves the classical
unitary trick (Weyl's averaging) for a finite-dimensional representation. Let `M` be a compact
topological group and `A : M →* (V →ₗ[ℂ] V)` a representation on a finite-dimensional complex
vector space `V` whose matrix coefficients `m ↦ ℓ(A(m) v)` are continuous for every vector `v`
and every linear functional `ℓ`. Then there are:

- a `HilbertRepresentation` `σ` of `M`, in any prescribed universe `w'` for its space;
- a complex-linear isomorphism `e : V ≃ σ.Space`;

such that `σ.Space` is finite-dimensional, `σ` is unitary (`HilbertRepresentation.IsUnitary`) and
`σ(m) (e v) = e (A(m) v)`. In particular `σ` acts continuously (`IsContinuousRepresentation`).

## Proof

1. **A coordinate inner product.** A basis of `V` gives an injective linear map
   `f : V → ℂⁿ` into Euclidean space. The functions `m ↦ f(A(m) v)` are continuous because their
   coordinates are matrix coefficients.
2. **Averaging.** Let `μ` be the Haar measure of `M` normalized on `M` itself
   (`Measure.haarMeasure ⊤`), for the Borel σ-algebra. Put
   `⟨x, y⟩ = ∫_M ⟨f(A(m⁻¹) x), f(A(m⁻¹) y)⟩ dμ(m)`. The integrand is continuous, hence
   integrable on the compact group. Sesquilinearity and conjugate symmetry pass through the
   integral. Positivity holds because the integrand of `⟨x, x⟩` is `‖f(A(m⁻¹) x)‖²`. If
   `⟨x, x⟩ = 0`, this continuous nonnegative function vanishes almost everywhere, hence everywhere
   since Haar measure charges open sets; at `m = 1` this gives `f(x) = 0`, so `x = 0`. These
   facts make `⟨·,·⟩` an `InnerProductSpace.Core`, which equips `V` with a normed inner product
   space structure.
3. **Invariance.** Left invariance of `μ` (`integral_mul_left_eq_self`) gives
   `⟨A(m₀) x, A(m₀) y⟩ = ⟨x, y⟩`.
4. **Euclidean model.** The standard orthonormal basis of `V` for the averaged inner product
   (`stdOrthonormalBasis`), followed by the relabelling `Fin k ≃ ULift (Fin k)`
   (`LinearIsometryEquiv.piLpCongrLeft`), is a linear isometry `e` from `V` onto
   `E = EuclideanSpace ℂ (ULift.{w'} (Fin k))`. Then `σ(m) = e ∘ A(m) ∘ e⁻¹` is unitary on `E` by
   step 3.
5. **Continuity.** `m ↦ σ(m) y` is continuous for each `y`, because its Euclidean coordinates are
   matrix coefficients of `A`. On the finite-dimensional space `E` this gives continuity of
   `m ↦ σ(m)` in operator norm (`continuous_clm_apply`), hence joint continuity of
   `(m, y) ↦ σ(m) y`.
