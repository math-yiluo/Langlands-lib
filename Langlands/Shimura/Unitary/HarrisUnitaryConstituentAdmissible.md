# Admissibility of the compact-finite constituents

Module `Langlands.Shimura.Unitary.HarrisUnitaryConstituentAdmissible` proves that the
compact-finite smooth constituent of a topologically irreducible closed invariant subspace of
`L²(Δ \ G¹)` is an admissible `(𝔤, K)`-module.

## Setting

`G¹ = HarrisUnitaryGroup n I d` with `0 < n`, `K = harrisUnitaryCompact n I d`, `Δ` a
subgroup with compact left quotient `Q`, `S∞ = harrisUnitarySmoothQuotient n I d Δ`, `π` a Lie
action on `S∞` differentiating right translation
(`IsHarrisUnitarySmoothQuotientDifferential n I d Δ π`), `L` a square-integrable realization.
`𝔤₀ = HarrisUnitaryLieModel n I d` is the real Lie model, and for a family `Y : Fin m → 𝔤₀`,
`harrisUnitarySquareSumOperator Δ Y = ∑_k D_{Y_k}²` is the sum of the squares of the real right
derivatives `harrisUnitaryRealRightAction Δ (Y k)` (module
`HarrisUnitaryQuotientPolynomialKernels`). The matrix units `E^i_{ab}`, the signs `ε^i_a`, the
Casimir operator `Ω = harrisUnitaryCasimir π` and the spanning family
`harrisUnitarySquareFamily n I d` are those of `HarrisUnitaryCasimir`. Below, `Y` is that
family reindexed by `Fin m` through `Fintype.equivFin`.

## Declarations

- `harrisUnitaryRealRightAction_eq_lie`: on `S∞`, the real right derivative along `Y ∈ 𝔤₀`
  is `π` of the inclusion of `Y` into the complex Lie algebra. Both are derivatives at `0`
  along the exponential curve `t ↦ exp(t Y)`, which is tangent to `Y`
  (`isHarrisUnitaryTangent_exp`), so they agree by uniqueness of derivatives.
- `span_harrisUnitarySquareFamily_equivFin`: the reindexed family spans `𝔤₀` over `ℝ`.
- `harrisUnitarySquareSumOperator_eq`: `harrisUnitarySquareSumOperator Δ Y =
  Ω - ∑_i ∑_{a,b} (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`, the sum-of-squares identity
  `sum_sq_harrisUnitarySquareFamily` combined with the previous item.
- `harrisUnitarySquareSumOperator_apply_of_casimir`: if `Ω f = c • f`, then the square-sum
  operator maps `f` to `c • f - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) (π(E^i_{ba}) f)`.
- `harrisUnitarySquareSumOperator_restrict`: on a subspace `V` of `S∞` stable under `π` on
  which `Ω` is the scalar `c`, the operator
  `T = c - ∑ (1 + ε^i_a ε^i_b) π_V(E^i_{ab}) π_V(E^i_{ba})`, built from the restricted Lie
  action `BGChase.restrictLie π V`, is the restriction of the square-sum operator.
- `isPiStable_harrisUnitaryCompactSquare`: for any `(𝔤, K)`-module `(ρ, π_V)` over the pair
  data `harrisUnitaryStabilizerPair n I d` (`IsGKModule`), the operator `T` above (with any
  `c`) preserves every subspace `W ⊆ ι → V` (finite `ι`) stable under the componentwise action
  of every `ρ k`. A term with `1 + ε^i_a ε^i_b = 0` vanishes. Otherwise `E^i_{ab}` and
  `E^i_{ba}` lie in the complexified compact Lie algebra
  (`harrisUnitaryMatrixUnit_mem_compactLie`), and the derivative clause of the
  `(𝔤, K)`-module gives componentwise stability under them (`isPiStable_of_mem_kAlgebra` of
  `GKCompactAnnihilator`).
- `isAdmissibleGKModule_harrisUnitaryConstituent` (**main theorem**): assume `Q` compact and
  `0 < n`. Let `H` be a nonzero closed subspace of `Lp ℂ 2 L.measure` with
  `L.rightAction g H ⊆ H` for all `g`, whose only closed invariant subspaces are `0` and `H`.
  Then `harrisUnitaryConstituent L H`, with the restricted compact action
  `harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi)`, satisfies
  `IsAdmissibleGKModule`: for every `m` and every continuous homomorphism
  `τ : K →* Matrix (Fin m) (Fin m) ℂ`, the space of `K`-intertwiners from `τ` to the
  constituent is finite-dimensional.

## Proof of the main theorem

By `exists_harrisUnitaryCasimir_eq_smul` (module `HarrisUnitarySmoothCasimir`), `Ω` acts by a
scalar `c` on every smooth function whose class lies in `H`, in particular on the constituent
`V`. Apply `finiteDimensional_gkIntertwiners_of_piStable` (module `GKCompactAnnihilator`) with
`S = S∞`, the operator `T` above on `V` (built from the restricted Lie action) and
`D = harrisUnitarySquareSumOperator Δ Y`:

- `T` is the restriction of `D` (`harrisUnitarySquareSumOperator_restrict`);
- `T` preserves every componentwise `K`-stable subspace of `ι → V`
  (`isPiStable_harrisUnitaryCompactSquare`, applied to the `(𝔤, K)`-module structure
  `harrisUnitaryConstituent_isGKModule` of `HarrisUnitarySmoothDifferential`);
- for every monic polynomial `p`, the kernel of `p(D)` on `S∞` is finite-dimensional
  (`finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel`, the elliptic regularity
  theorem of `HarrisUnitaryQuotientPolynomialKernels`, applicable because `Y` spans `𝔤₀`).

Hence every intertwiner space `gkIntertwiners _ m τ` is finite-dimensional. Continuity of `τ`
is not used.

## Source

Harish-Chandra's admissibility theorem in the form of N. Wallach, *Real reductive groups I*,
Pure and Applied Mathematics 132, Academic Press, 1988, Theorem 3.4.10, printed p. 85: an
irreducible unitary representation is admissible. Wallach's proof uses Lemma 1.6.5 (printed
p. 34): every element of `Z_G(𝔤)`, the subalgebra of `Ad(G)`-invariant elements of `U(𝔤_ℂ)`,
acts on `H_K` by a scalar. The Casimir operator `C` is one such element (see
`HarrisUnitarySmoothCasimir`). Its scalar action makes `ℂ[C] v` finite-dimensional for every
`v ∈ H_K`, which is the hypothesis of Theorem 3.4.9 (printed p. 85). In the proof of 3.4.9 he
writes the elliptic operator `Δ = C - 2 C_K = ∑ X_j²` (with `C_K` the Casimir operator of the
compact subgroup and `X_j` orthonormal for the form `-B(X, θY)`), observes that a monic
polynomial in `Δ` kills the matrix coefficients of each `K`-finite vector, and concludes by
analytic elliptic regularity that these vectors are analytic. In the proof of 3.4.10 he takes a
nonzero `K`-finite vector `v` and the `(𝔤, K)`-submodule `V = U(𝔤) span(π(K) v)` it generates
with its `K`-translates. By Lemma 1.6.5 every element of `Z_G(𝔤)` acts on `V` by a scalar, so
`Z_G(𝔤) w` is finite-dimensional for every `w ∈ V`, and Corollary 3.4.7 (printed p. 84: a
finitely generated `(𝔤, K)`-module `V` with `dim Z_G(𝔤) w < ∞` for every `w ∈ V` is
admissible) shows that `V` is admissible. Analyticity (Proposition 1.6.6) makes the closure of
`V` `G`-invariant, hence equal to `H` by irreducibility, and since the `K`-isotypic components
of `V` are finite-dimensional, hence closed, the closure of `V` has the same isotypic
components as `V`, so `H_K = V`. The forward implication of Theorem 3.4.11 (printed pp. 85–86) refers
back to this argument.

The Lean proof keeps the elliptic operator but replaces analyticity by finite-dimensionality
of polynomial kernels. The identity `∑ Y_k² = Ω - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`
plays the role of `Δ = C - 2 C_K`. Because the subtracted terms come from the complexified
compact Lie algebra, a single monic polynomial in `∑ Y_k²` kills the images of all
intertwiners from a fixed `τ` (`GKCompactAnnihilator`). The kernels of monic polynomials in
`∑ Y_k²` on the compact quotient are finite-dimensional
(`HarrisUnitaryQuotientPolynomialKernels`), which gives the finite-dimensional intertwiner
spaces directly. This route is derived for the Library. Wallach's Lemma 3.3.4, printed p. 81,
says that admissibility of a `(𝔤, K)`-module is equivalent to finite-dimensionality of
`Hom_K(W, V)` for every finite-dimensional `K`-module `W`; this is the form of
`IsAdmissibleGKModule`.
