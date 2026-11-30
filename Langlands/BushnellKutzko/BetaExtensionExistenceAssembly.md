# Existence of `β`-extensions from the maximal order

Module: `Langlands.BushnellKutzko.BetaExtensionExistenceAssembly`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993):
- Theorem (5.2.2), printed p. 166 (PDF p. 178);
- the reduction "by (5.2.5)(ii), it is enough to treat the case `𝔅 = 𝔅_M`" in the proof of
  (5.2.7), printed p. 170;
- the final proof of (5.2.2), printed p. 175.

## Statements

- `betaExtensionNonscalarExistence_of_maximal`. `BetaExtensionNonscalarExistenceStatement` (the
  existence part of (5.2.2) for nonscalar `β`) follows from five statements:
  - `MaximalOrderBetaExtensionStatement`: existence for maximal `𝔅`;
  - `HeisenbergRepresentationStatement`: existence of Heisenberg representations, BK93 (5.1.1);
  - `SimpleCharacterTransferStatement`: BK93 (3.6.1);
  - `NestedBetaExtensionInductionStatement`: BK93 (5.2.5);
  - `NestedBetaExtensionTransferStatement`: the reduction step of BK93 (5.2.7).
- `betaExtension_of_maximal_and_transfer` derives `BetaExtensionStatement` (BK93 (5.2.2)(i)–(ii))
  from `MaximalOrderBetaExtensionStatement` and `SimpleCharacterTransferStatement`.
  The existence argument uses `heisenbergRepresentation_of` for the representation on the
  maximal order and the two theorems `nestedBetaExtensionInduction` and
  `nestedBetaExtensionTransfer` to return to the original order.
  `betaExtension_of_dimension_and_nonscalar` supplies scalar existence and the classification
  of extensions, using the dimension formula (5.1.8) from `heisenbergIntertwiningDimension`.

## Nonscalar existence

Take a nonarchimedean local field `F`, an `F`-vector space `V`, and an additive
character `ψF` satisfying `IsBKAdditiveCharacter`. Fix a simple stratum
`S = [𝔄, n, 0, β]` with `F[β]` nonscalar and a defining-sequence choice `q` for `S`.
The simple-character set and groups on `𝔄` use `q.tail`. Let `θ ∈ C(𝔄, 0, β)`
for `ψF`, and let `η` be a Heisenberg representation of `J¹(β, 𝔄)` over `θ`.

1. `exists_simple_stratum_period_one_refining` gives `[𝔄_M, n_M, 0, β]` with `𝔅_M` maximal and
   every lattice of `𝔄_M` a lattice of `𝔄`.
2. Choose a defining sequence for it, by the published pure-stratum approximation
   (`Stratum.exists_exact_definingSequenceChoice`).
3. Transfer `θ` to `θ_M ∈ C(𝔄_M, 0, β)`, agreeing with `θ` on `H¹ ∩ H¹_M`.
4. Apply Heisenberg existence to obtain `η_M` over `θ_M`, then maximal-order
   existence to obtain a `β`-extension `κ_M` of it.
5. The induction statement, applied with `𝔄₁ = 𝔄_M` and `𝔄₂ = 𝔄`, gives `κ` on `J(β, 𝔄)` with
   `κ|J¹ = η` and the induction relation. The transfer statement makes `κ` a `β`-extension.
6. Finally, `κ` is moved to a coordinate space (`betaExtension_on_coordinates`).
