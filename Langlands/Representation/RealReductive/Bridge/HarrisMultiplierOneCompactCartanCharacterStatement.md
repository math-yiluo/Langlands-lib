# Harish-Chandra's compact Cartan character formula on the multiplier-one Harris group, in his normalization

The file defines three functions of weights of the diagonal torus and states
`Langlands.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement`, which it
does not prove. The statement is Harish-Chandra's formula for the character of a discrete
series on the regular elements of a compact Cartan subgroup (Harish-Chandra, *Discrete
series for semisimple Lie groups II*, Acta Math. 116 (1966), §41, Theorem 16, p. 96),
specialized to the irreducible summands of the restriction of a Harris discrete series to
the multiplier-one subgroup `H = ker ν`, and written in Harish-Chandra's normalization: with
the parameter `λ` (called `lam` in Lean), the roots positive on `λ`, their half-sum `δ` and
the characters `ξ_{wλ - δ}`.

## The weight functions

Weights of the diagonal torus `∏_τ U(1)^n` are families `I → Fin n → ℝ`, one coordinate
vector per real place `τ`; the roots are the `e_a - e_b`, `a ≠ b`, in each block.

- `harrisPositiveHalfSum lam` is the half-sum `δ` of the roots `e_a - e_b` with
  `lam τ a > lam τ b`, the roots positive on `lam`. Its coordinate `(τ, c)` is
  `(#{b | lam τ b < lam τ c} - #{a | lam τ c < lam τ a}) / 2`.
- `harrisPositiveRootProduct lam x` is `∏_{α > 0} (1 - ξ_{-α}(x))` over the same roots, at
  the point with diagonal entries `x`; for `α = e_a - e_b` the character `ξ_{-α}` takes the
  value `x_b / x_a`.
- `harrisTorusCharacter m x` is the complex-power monomial `∏_{τ, c} x_{τ, c} ^ {m_{τ, c}}`
  for a real coordinate weight `m`. For an integral weight `m` the powers are integral
  powers, and at a point `x` of the diagonal torus the monomial is the value `ξ_m(x)` of the
  torus character of weight `m`. For a nonintegral weight it is not a character of the
  torus: for `m` equal to `1/2` at one coordinate and `0` elsewhere, the element with entry
  `-1` at that coordinate and `1` elsewhere is sent to `i`, while its square, the identity,
  is sent to `1`. The statement applies it only to the weights `wλ - δ`, which are integral
  (see below), so there it is the torus character `ξ_{wλ - δ}`.

## The statement

The hypotheses are those of `HarrisMultiplierOneDiscreteSeriesCharacterStatement`: a
central character `χ`, a Haar measure `μ` on `G₁`, a discrete series `P` with central
character `χ⁻¹`, an irreducible `(𝔤, K)`-submodule `S` of its compact-finite vectors with
the action `harrisSummandAction` of `H` on its closure, and weights `ν τ` such that in every
matrix block the Gelfand central elements act on `S` by `VermaShifted.character n (ν τ)`.

The conclusion is a parameter `lam : I → Fin n → ℝ` such that

- every `lam τ` has distinct entries (`λ` is regular);
- `lam τ c - ((n - 1)/2 - c)` is an integer for every `τ, c`: `λ - ρ` is integral, where
  `ρ = ((n - 1)/2 - c)_c` in each block is the half-sum of the upper-triangular roots;
- in every block `lam τ` is a permutation of `(ν τ c + c - (n - 1)/2)_c`, which fixes the
  infinitesimal character;

and every regular character function `Ψ` of the action (`IsMultiplierOneRegularCharacter`)
takes, at every `g ∈ H` whose matrices are diagonal with distinct entries `d`, the value

  `Ψ(g) = (-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{wλ - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))`.

Here `W_K` is the signature subgroup `harrisSignatureWeylSubgroup` (the permutations fixing
the negative coordinate at the distinguished place, all permutations at the other places),
acting on weights by `(wλ)_{τ, c} = λ_{τ, w_τ⁻¹ c}`, and `det(w)` is `harrisWeylSign`, the
product of the signs of the permutations.

Every weight `wλ - δ` in the sum is integral. Write it as `w(λ - ρ) + (wρ - δ)`. The first
term is integral because `λ - ρ` is. In each block the coordinates of `ρ` are the numbers
`(n - 1)/2 - c`, and, since `λ τ` has distinct entries, so are those of `δ` in some order:
at `c` the coordinate of `δ` is `(n - 1)/2` minus the number of `a` with `λ τ a > λ τ c`.
So all coordinates of `wρ` and of `δ` lie in `(n - 1)/2 + ℤ`, and their difference is
integral. Hence `harrisTorusCharacter (wλ - δ) d` is the value at `d` of the torus character
`ξ_{wλ - δ}`.

## Relation to Harish-Chandra's theorem

Harish-Chandra 1966, §41, Theorem 16, p. 96, and Knapp, *Representation theory of
semisimple groups* (1986), Theorem 12.7, p. 436, give for a discrete series `ω` of a
connected semisimple group with a compact Cartan subgroup a regular parameter `λ`, with
`λ - ρ` analytically integral and the infinitesimal character of `ω` that of `λ`, such that
on the regular elements of the compact Cartan subgroup the character of `ω` is
`(-1)^q Σ_{w ∈ W_K} det(w) ξ_{wλ - δ} / ∏_{α > 0} (1 - ξ_{-α})`, the positive roots being
those positive on `λ` and `δ` their half-sum. The page of
`HarrisMultiplierOneDiscreteSeriesCharacterStatement` explains the passage from
`H₀ = ∏_τ SU(p_τ, q_τ)` to `H = ∏_τ U(p_τ, q_τ)` and the integrality of `λ - ρ` on the
diagonal torus of `H`; the formula above is the result of that passage, before the
translation into diagonal coordinates made there. Here `q = n - 1`: only the
distinguished place is noncompact, of signature `(n - 1, 1)`.

The infinitesimal character: a vector of weight `ν τ` annihilated by the strictly lower
matrix units has the infinitesimal character of the parameter `ν τ - ρ`, whose
coordinates are `ν τ c + c - (n - 1)/2`. So `λ`, which has the same infinitesimal
character, is in every block a permutation of these coordinates.

The statement asserts the formula for every regular character function `Ψ`, not for one.
Two such functions agree on the regular set. In `IsMultiplierOneRegularCharacter` the test
functions are functions on `G` with central character `χ` whose restriction to `G₁`
vanishes outside `H`. Every smooth function of compact support on `H` arises as the
restriction of such a test function: `H` is an open subgroup of `G₁`, so the function
extends by zero to a smooth function of compact support on `G₁`, and
`Langlands.Shimura.KottwitzReal.TestFunction.ofNormOne` extends that to `G` by the
character `r ↦ χ(r)` of the positive real scalars. This extension needs the continuity of
that character, which holds because `χ⁻¹` is the central character of `P`
(`Langlands.Shimura.KottwitzReal.RealRepresentation.continuous_of_hasCentralCharacter`).
So the difference of two regular character functions is continuous on the open regular set
of `H` and has integral zero against every smooth function of compact support on `H`.
Hence it vanishes on the regular set.

The statement `HarrisMultiplierOneDiscreteSeriesCharacterStatement` writes the same formula
with a strictly decreasing integral weight, a permutation and the Weyl denominator
`harrisWeylDenominator`. The paired Markdown for
`HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement` describes this change of
normalization.
