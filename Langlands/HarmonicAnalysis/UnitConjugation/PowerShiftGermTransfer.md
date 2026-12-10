# The value at zero from regular orbital integrals after a power shift

On finite products `∏ A_i` and `∏ B_i` of central simple algebras over nonarchimedean local fields
`K_i` of characteristic zero, with `A_i ≅ M_{n_i}(K_i)`, `B_i ≅ M_{m_i}(D_i)` of reduced degree `n_i`, and common
maximal subfields `T_i` of degree `n_i` over `K_i` embedded by `iA`, `iB`, the product elliptic germ
identity (`ProductInnerFormEllipticGermIdentityStatement`) compares the values at zero of two
test functions whose orbital integrals agree at regular points of the tori. This module adds a
power shift: the orbital integrals of `g_A` are taken at `(1 + a)^d - 1` instead of `a`, for a
positive exponent `d`. Both theorems below assume `CharZero (K_i)` and `0 < d`. Positivity is
used when the power shift test transfer is applied: for `d = 0` the shifted element is
identically zero, and its centralizer can be larger than the torus.

## Main declarations

- `piTorusEmbedding`: the componentwise embedding `∏ T_i → ∏ A_i` of a family of algebra maps;
  it is continuous (`continuous_piTorusEmbedding`).
- `germ_value_of_powerShift_matching`: assume the product elliptic germ identity and the power
  shift test transfer (`PowerShiftTestTransferStatement`). Let the fields `K_i` have
  characteristic zero and let `d > 0`. Let the unit measures on `∏ A_i` and
  `∏ B_i` be the products of the reduced-trace unit Haar measures for characters `ψ_i`. If for
  regular `a ∈ ∏ T_i` near zero (coordinates generating the `T_i`) the orbital integrals of `g_A`
  at the power shift of `iA(a)` equal those of `g_B` at `iB(a)`, for centralizer measures that are
  images of one Haar measure on `(∏ T_i)ˣ`, then `g_A(0) = ∏ (-1)^{n_i - m_i} g_B(0)`.
- `unitsContinuousMulEquiv`: a ring isomorphism that is a homeomorphism induces an isomorphism of
  topological unit groups.
- `schwartzBruhatCompHomeomorph`: a Schwartz–Bruhat function composed with a homeomorphism.
- `germ_value_of_sliceMatching`: under the same hypotheses (characteristic-zero `K_i`, `d > 0`),
  the same conclusion for algebras `S_A ≅ ∏ A_i`, `S_B ≅ ∏ B_i`
  identified through ring isomorphisms that are homeomorphisms, with test functions `b_A`, `b_B`
  on `S_A`, `S_B` and slice points `u_A`, `u_B` with `u_A - 1` corresponding to the power shift of
  `a` and `u_B - 1` to `a`.

## Proofs

`germ_value_of_powerShift_matching`: the power shift test transfer gives a neighbourhood `N` of
zero and a test function `f_A` on `∏ A_i` such that for `Y ∈ N` the orbital integrand of `f_A` at
`Y` is that of `g_A` at the power shift of `Y`, and `Y` and its power shift have the same
centralizer. Evaluating at `Y = 0` gives `f_A(0) = g_A(0)`. The product elliptic germ identity is
applied to `f_A` and `g_B`: at a regular torus point `a` near zero, the centralizers of `iA(a)` and
of its power shift coincide, so the identity map of `(∏ A_i)ˣ` carries the centralizer data at
the power shift to those at `iA(a)` (`isCompatible_map_cosetHomeomorph`), and the matching
hypothesis gives the required equality of orbital integrals.

`germ_value_of_sliceMatching`: transport the test functions, the unit measures and the slice
points to the products through the given isomorphisms (`unitsContinuousMulEquiv`,
`schwartzBruhatCompHomeomorph`, and the transport lemmas of `OrbitalIntegrandTransport`) and apply
`germ_value_of_powerShift_matching`.

## Origin

The germ identity on inner forms is the comparison of Shalika germs at the identity for
`GL_n` and its inner forms (the sign `(-1)^{n - m}` is the Kottwitz sign); see J. Arthur and
L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, §3. The power shift lets one compare a norm `(1 + a)^d` with `1 + a` near the identity.
