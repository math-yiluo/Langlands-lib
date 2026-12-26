# Representations of `GL_N(E)` with Arthur's action

The module `Langlands.Endoscopy.CoTempered.ArthurRow` proves
`Langlands.Endoscopy.CoTempered.ArthurRowStatement` from
`Langlands.Endoscopy.CoTempered.MixedRows`.

Let `E/F` be an extension of `p`-adic fields with an optional quadratic Weil lift `lift`.
When `lift = none`, take `E` to be the base extension and use untwisted duality.
For each `j : Fin n`, let `Y j` be an A-parameter of the Weil group of `E` of degree `d j`,
conjugate-self-dual of some parity for the conjugation data of `lift`. Assume that
`N = ∑ j, d j` is positive. Let `σ` be a continuous automorphism of `E` over `F` with
`hσ : σ * σ = 1` and `σ = 1 ↔ lift = none`. Fix a `σ`-invariant additive character `ψW`
of `E` and a full correspondence `c` for `GL` over `E`.

Then `MixedOperators.ArthurRow σ hσ ψW c Y` is nonempty. Its data include a smooth
representation of `GL_N(E)`, irreducible of finite length, with
L-parameter `⊕ associatedArtinRep (Y j)` under the Artin normalization of `c`, carrying an
action of the pinned twist `θ = glTwist σ N hσ` induced from the operator on a standard
module that fixes a nonzero Whittaker functional for the generic character of `ψW`
(Arthur's normalization, Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv 2410.13504, §1.4).

## Proof

The theorem `arthurRow` applies `arthurRowReduction` from
`Langlands.Endoscopy.CoTempered.ArthurRowReduction` to the two inputs specified in
`Langlands.Endoscopy.CoTempered.ArthurRowInputs`. The reduction chooses an irreducible
representative `π` of the automorphic class attached by `c` to the direct-sum parameter.

1. `conjugateSelfDualTwist` from `Langlands.Endoscopy.CoTempered.ConjugateSelfDualTwist`
   proves `ConjugateSelfDualTwistStatement`. Applied to `π` and its parameter, it gives
   a linear equivalence `S` satisfying `S (π(g) v) = π(θ(g)) (S v)`.
2. `twistStableNormalization` from `Langlands.Endoscopy.CoTempered.ArthurNormalization`
   proves `TwistStableNormalizationStatement`. It uses the existence of `S` and
   irreducibility of `π` to obtain a twisted action on `π` together with a witness of
   `MixedOperators.ArthurNormalized` for `ψW`.

The reduction uses `SmoothRep.hasFiniteLength_of_isIrreducible` to supply finite length
and combines these data into an element of `MixedOperators.ArthurRow σ hσ ψW c Y`.
