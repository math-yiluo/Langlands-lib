# Unitarity continuation for normalized induction

`normalizedInduction_unitarizable_of_opposite_power_map` concerns a unimodular locally compact
nonarchimedean group `G` (`hG`: its modular character is trivial), a closed semidirect
decomposition `P = M ⋉ U` with `P` closed and the coset space `P \ G` (`LeftQuotient P`)
compact, and the hypothesis `hδ` that the modular character of `P` is the restriction of the
modular character of the action on `U`. Let `A` be a smooth representation of `M` with an invariant positive Hermitian form `b`, let `τ` be
the normalized inducing representation of `P` built from `A`, and let `H` be an Iwasawa height on
`P`. For a preconnected set `J ⊆ ℝ` containing `0`, write `I s` for smooth induction of the real
power twist of `τ` by the height modulus with exponent `s`.

The theorem states: if every `I s` with `s ∈ J` is admissible and irreducible, and for each such
`s` some intertwining map `I s → I (-s)` is nonzero on some vector, then every `I s` with `s ∈ J`
is unitarizable.

## Proof

The height identifies all members `I s` with one family `π s` on the common carrier of smooth
functions for `τ`, agreeing on the compact open subgroup of the height, with continuous scalar
matrix coefficients. Integrating the pairing of `b` over `G` against a measure that is invariant
for functions with the modular `P`-covariance (`exists_compactQuotient_measure`) gives a positive
form `c` on the carrier. The height factors at `s` and `-s` cancel pointwise
(`IwasawaHeight.inner_eval_family_neg`), so `c` pairs `π s` with `π (-s)` invariantly. At `s = 0`
this makes `c` an invariant positive form.

Composing a nonzero intertwiner `I s → I (-s)` with the identifications gives `F : π s → π (-s)`
with `F v₀ ≠ 0`. Then `(v, w) ↦ c(v, F w)` is a nonzero `π s`-invariant sesquilinear form. It is
nonzero because `c(F v₀, F v₀) ≠ 0` by definiteness. `unitarizabilityContinuation` now applies on
`J`, and the identifications transfer unitarizability back to `I s`. The argument follows the
continuation step sketched in the proof of Proposition 1.11 of Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13
(1980), §1.11, p. 175.
