# Density of twisted conjugation from a tangent computation

Module `Langlands.GroupScheme.Absolute.TwistedConjugationDensity`, namespace
`Langlands.GroupScheme.TwistedConjugation`.

## Source

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
Lemma 7.3 and the second half of its proof (printed p. 50). For an endomorphism `σ` of a
connected linear algebraic group `G` fixing a Borel subgroup `B`, Steinberg shows that the
image of `(x, b) ↦ x b σ(x)⁻¹` contains a nonempty open set: the differential of this map at
`(1, b)`, followed by translation to `1`, has image `𝔟 + (1 - d(i_b σ)) 𝔤` (up to the adjoint
action of `b`), where `i_b` is conjugation by `b`. Choosing `b` so that `i_b σ` fixes a maximal
torus `T` of `B`, and then moving `b` by a sufficiently general element of `T`, he arranges that
`i_b σ` fixes no nonzero vector of the Lie algebra of the opposite unipotent radical, so that the
image is all of `𝔤` (he first reduces to a semisimple `G`).

This module proves the density statement in a form that avoids the reduction to semisimple
groups: the grading of `Lie(G)` by the roots of `T` is replaced by the weight-space grading of a
cocharacter `χ`, and the hypotheses are that `dσ` preserves this grading and that the weight-zero
part lies in the Lie algebra of the subgroup. The closedness half of Lemma 7.3 is the module
`Langlands.GroupScheme.Absolute.TwistedConjugationClosedImage`, which also defines
`twistedConjugation`.

## Declarations

Group schemes are `GroupScheme (Spec (CommRingCat.of k))` for a field `k`; rational points are
morphisms from `Over.mk (𝟙 (Spec (CommRingCat.of k)))`.

- `isTangentSurjectiveAt_twistedConjugation j σ z₀ h` — for `j : H ⟶ G`, an endomorphism
  `σ : G ⟶ G` and a rational point `z₀` of `H` with image `g₀ = j(z₀)`: if every element `W` of
  the Lie kernel `lieKernel G k` (the tangent vectors at `1` over the dual numbers) can be
  written `Ad(g₀⁻¹)(X) · dj(ξ) · dσ(X)⁻¹` with `X ∈ lieKernel G k` and `ξ ∈ lieKernel H k`
  (the group law on `lieKernel` is the addition of tangent vectors), then
  `(twistedConjugation j σ).left` is surjective on rational tangent vectors at the point
  `(1, z₀)` of `G × H` (`IsTangentSurjectiveAt`).
- `exists_sub_add_eq p hp A f c hA hf hc w` — linear algebra. Let `V` be a finite-dimensional
  vector space, `p : ℤ → Submodule K V` with `⨆ n, p n = ⊤`, `A` acting on each `p n` as the
  scalar `c n`, and `f` preserving each `p n`. If for every `n ≠ 0` with `p n ≠ ⊥` the scalar
  `c n` is not an eigenvalue of `f`, then every `w ∈ V` equals `A x - f x + y` for some `x ∈ V`
  and `y ∈ p 0`.
- `exists_unit_zpow_notMem hS hE` — over an infinite field, for a finite set `S` of integers
  and a finite set `E` of field elements there is a unit `c₀` with `c₀ ^ n ∉ E` for every
  nonzero `n ∈ S`.
- `denseRange_twistedConjugation j σ χ hσ h0` — **main result.** Let `k` be algebraically
  closed, `G` a smooth affine group scheme over `k` with connected underlying space, `H` a
  smooth affine group scheme, `j : H ⟶ G`, `σ : G ⟶ G` and `χ : 𝔾_m ⟶ H`. Suppose that
  - `hσ`: for every `n : ℤ`, the differential `Lie.targetMapLinear σ k` maps the weight space
    `weightSpace (χ ≫ j) (Gm.powerHom _ n)` of `𝔾_m` acting on `Lie(G)` through `χ ≫ j` into
    itself;
  - `h0`: the weight-zero space `weightSpace (χ ≫ j) (Gm.powerHom _ 0)` lies in the image of
    `Lie.targetMapLinear j k`.

  Then `(twistedConjugation j σ).left : G × H ⟶ G`, `(x, h) ↦ x j(h) σ(x)⁻¹`, has dense range.
  The proof is elaborated with `maxHeartbeats 400000`.

## Proof of `denseRange_twistedConjugation`

1. Write `p n` for the weight space of weight `n` of `χ ≫ j` on `Lie(G)` and `f` for `dσ`.
   Only finitely many `p n` are nonzero (`IsSplitTorus.finite_weightSupport` for `𝔾_m`), and
   `f` has finitely many eigenvalues (`Module.End.finite_hasEigenvalue`). As `k` is infinite,
   `exists_unit_zpow_notMem` gives `c₀ ∈ kˣ` such that `c₀ ^ n` is not an eigenvalue of `f`
   for every `n ≠ 0` with `p n ≠ 0`.
2. Let `u` be the point of `𝔾_m` given by `c₀`, `g₀⁻¹ = χ(u)` pushed into `G`, and `z₀ = χ(u⁻¹)`
   in `H`, so that `j(z₀) = g₀`. The adjoint action `Ad(g₀⁻¹) = adjoint G k (u ≫ χ ≫ j)` acts on
   `p n` as the scalar `c₀ ^ n` (`mem_weightSpace`, `characterValue_powerHom`), and the `p n`
   span `Lie(G)` (`DynamicLie.weightCoeffs_sum`).
3. Given `W`, `exists_sub_add_eq` with `A = Ad(g₀⁻¹)` gives `x` and `y ∈ p 0` with
   `Ad(g₀⁻¹)(x) - dσ(x) + y = W`. By `h0`, `y = dj(ξ)`. Translated to the multiplicative notation
   of `lieKernel`, this is the hypothesis of `isTangentSurjectiveAt_twistedConjugation`, so the
   twisted conjugation map is surjective on tangent vectors at `(1, z₀)`.
4. `G × H` is smooth (`smooth_tensor`) and `G` is irreducible
   (`DynamicConnected.irreducibleSpace_of_smooth`); `denseRange_of_isTangentSurjectiveAt` turns
   tangent surjectivity at a rational point into dense range.

The tangent criterion itself is a computation with dual-number points: a tangent vector `t` at
`g₀` is written `g₀ · w` with `w` in the Lie kernel; for the decomposition
`w = Ad(g₀⁻¹)(X) · dj(ξ) · dσ(X)⁻¹`, the dual-number point `(X, z₀ · ξ)` of `G × H` lies over
`(1, z₀)` and maps to `t`.

Steinberg's "sufficiently general element of `T`" is the point `z₀ = χ(c₀⁻¹)`; the condition that
`i_b σ` fixes no nonzero vector of the opposite unipotent Lie algebra becomes the
condition that no `c₀ ^ n` (`n ≠ 0`) is an eigenvalue of `dσ` on the graded pieces.
