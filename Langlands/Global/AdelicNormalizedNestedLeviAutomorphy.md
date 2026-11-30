# Automorphy of normalized nested Levi slices

## Statement

Let `t : NestedLeviParabolic fam J₁ J` be nested Levi parabolic data for standard
indices of a standard parabolic family: `t.P` is the parabolic `P_{J₁} ∩ M_J` of
the Levi `M = M_J`. Fix subgroups `K` of `G(𝔸)` and `K_M` of `M(𝔸)` and a matrix
representation `rho` of `G`. `NormalizedNestedLeviAutomorphyStatement` has the
following hypotheses.

- `J₁ ≤ J`.
- `K` is a maximal compact subgroup of `G(𝔸)`, it is Iwasawa for the minimal
  parabolic, and its trace on every standard Levi is maximal compact there.
- `rho` is a closed embedding.
- The image of `K_M` in `G(𝔸)` lies in `K`.
- `ψ` is automorphic on the parabolic quotient of the smaller parabolic `P_{J₁}`
  (`fam.IsAutomorphicOn ... J₁ ψ`).

The conclusion: for every `k ∈ K`, the normalized Levi slice

\[
m \;\longmapsto\; \texttt{normalizedLeviValue}\ \psi\ m\ k
  \;=\; \delta_{P_J}^{-1/2}(m)\,\psi(m k), \qquad m \in M(\mathbb A),
\]

is an automorphic function on `M(𝔸)` for the parabolic quotient subgroup of `t.P`
(`IsAutomorphicFunctionOn`), with the infinite part of `K_M` and the restriction of
`rho` to `M`.

## Proof

Let `μ` be the restriction to `P_{J₁}` of minus the half-modulus parameter of
`P_J`. The twist of `ψ` by `μ` is again automorphic on the quotient of `P_{J₁}`
(`parameterTwistAutomorphy_of_centerFinite`, with the centre finiteness supplied
by `parabolicLeviCenterRestriction`). The radical of `P_J` is contained in that of
`P_{J₁}` (`radical_le_of_le`), and the radical and the rational Levi points of
`t.P` map into the parabolic quotient subgroup of `P_{J₁}`. Therefore
`automorphicLeviPullback` applies: the pullback to `M(𝔸)` of the right translate
by `k` of the twisted function is automorphic for `t.P`.

An Iwasawa factorization of `m k` for `P_{J₁}` is one for `P_J` through the
inclusion `P_{J₁} ⟶ P_J`, so the height character of `P_{J₁}` at the restricted
parameter `μ` equals the height character of `P_J` at minus the half modulus,
which at `m k` is \(\delta_{P_J}^{-1/2}(m)\). Hence the pullback is the normalized
Levi slice.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, p. 16: in (4.1) the function `φ_{M_Q, k}` on `M_Q(𝔸)` is the restriction of
`φ` to `M_Q k`, normalized, and it is used as an inducing form for the parabolic
`P ∩ M_Q` of `M_Q`. The source does not state its automorphy separately; it is
derived here from the Library's Levi pullback of automorphic functions.
