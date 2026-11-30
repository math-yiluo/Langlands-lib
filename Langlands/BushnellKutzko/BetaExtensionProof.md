# Existence and classification of `β`-extensions

`betaExtension` proves `BetaExtensionStatement` at the five independent
universes for `F`, `V`, and the carriers of `η`, `κ`, and `κ'`. For every
nonarchimedean local field `F` and `F`-vector space `V`, take an additive
character `ψF` satisfying `IsBKAdditiveCharacter`, a simple stratum
`S = [𝔄, n, 0, β]`, and any defining-sequence choice `q` for `S`. The
groups `J = J(β, 𝔄)`, `J¹ = J¹(β, 𝔄)`, and the simple-character set use
`q.tail`. Let `θ ∈ C(𝔄, 0, β)` for `ψF`, and let `η` be a representation
of `J¹` satisfying `IsHeisenbergRepresentation` over `θ`.

An `IsBetaExtension` is a smooth finite-dimensional representation of `J`
whose restriction to `J¹` is equivalent to `η` and which is intertwined
by every element of `B_β^×`. Part (i) gives such a representation on
`Fin d → ℂ` for some `d ∈ ℕ`.
For any `β`-extension `κ` of `η` and any smooth finite-dimensional
irreducible representation `κ'` of `J`, part (ii) states that `κ'` is a
`β`-extension of `η` exactly when it is equivalent to
`κ.tprod (characterRepresentation ξ)` for a character `ξ : J →* ℂˣ`
trivial on `J¹` with the prescribed determinant on `U(𝔅_β)`.
Write `E = F[β]`, `𝔬_E = subfieldIntegers F E`, and `k_E` for its
residue field. The prescription is that some character `χ` of `k_E^×`
gives `ξ(relativeEndUnits E x) = χ(a mod 𝔭_E)` whenever `x ∈ Aut_E(V)`
maps into `U(𝔅_β)` and the unit `a ∈ 𝔬_E^×` represents `det_E(x)`.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), Theorem (5.2.2)(i)–(ii),
printed p. 166 (PDF p. 178), and its proof on printed pp. 166–175. The source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

The proof applies `betaExtension_of_maximal_and_transfer` to
`maximalOrderBetaExtension` and `simpleCharacterTransfer`.

## Existence

In the scalar case, `betaExtension_exists_of_scalar` uses
`H¹ = J¹ = U¹(𝔄)` and `J = U(𝔄)`. The determinant description of the simple
character gives an ambient character extending it. Its restriction to `J`
is smooth because the trace formula on deep units and the conductor
condition on `ψF` give triviality there. All ambient units intertwine the
restricted character. Irreducibility of `η` identifies its carrier with the
character line and supplies the required restriction equivalence on `J¹`.

In the nonscalar case, `exists_simple_stratum_period_one_refining` gives a
coarser chain with the same parameter `β` and a maximal relative order.
The transfer of (3.6.1) gives a simple character on that chain agreeing
with the given one on the intersection of the level-one `H` groups.
The Heisenberg representation on the coarser chain has a `β`-extension
by maximal-order existence. `nestedBetaExtensionInduction` then gives
an extension of `η` on the original chain with the prescribed coinduction
equivalence. `nestedBetaExtensionTransfer` uses that equivalence to give
intertwining by every element of `B_β^×`. In both cases
`betaExtension_on_coordinates` transports the extension to `Fin d → ℂ`.

## Classification

The group properties give normality of `J¹` in `J`. Two `β`-extensions
have equivalent irreducible restrictions to `J¹`. The action on the
one-dimensional space of maps between those restrictions gives the
character `ξ` of `J`, trivial on `J¹`, with `κ' ≅ κ ⊗ ξ`.
For each `y ∈ B_β^×`, (5.1.8) gives a one-dimensional space of
`y`-intertwiners of `η`. The intertwining of both extensions forces `ξ`
to agree with its conjugate on `J ∩ y⁻¹ J y`. The residue determinant
criterion on the relative chain then gives the character `χ` of `k_E^×`
and the determinant condition on `ξ | U(𝔅_β)`.

Conversely, a character `ξ` with that determinant condition agrees
with its conjugate on the relative units in the intertwining
intersection because determinants are invariant under conjugation.
The relative double-coset identity (1.6.1) gives a factorization of
each element of `J ∩ y⁻¹ J y` into a relative unit and an element of
`J¹`, each remaining in its own subgroup under conjugation by `y`.
Triviality on `J¹` extends the character agreement to the entire
intersection. Twisting therefore preserves the restriction equivalence
with `η` and the nonzero intertwiners required of a `β`-extension.
