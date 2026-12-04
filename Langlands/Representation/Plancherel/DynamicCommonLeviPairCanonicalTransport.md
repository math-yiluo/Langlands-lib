# The canonical opposite scalar through a common-Levi pair of another base

Let `χ` be a cocharacter of `G` with centralizer `M`, and let `ψ`, `ψ'` be
two cocharacters with the same centralizer, such that `P(ψ') = P(ψ)⁻` and
`U(ψ') = U(ψ)⁻` as subgroups of `G(F)`. A representation `X` of `M(F)` then
has two descriptions of the round-trip scalar of the opposite pair
`(P(ψ), P(ψ)⁻)`:

- the canonical rational scalar `conditionalCanonicalRationalScalar` of `ψ`,
  for `X` viewed as a representation of `Z_G(ψ)(F)`
  (`changeRepresentation χ ψ hψ X`), in the unramified function field of the
  centralizer scheme of `ψ`;
- the fraction extracted from the continued composite of the actual compact
  pair families `J_{P(ψ')|P(ψ)}` and `J_{P(ψ)|P(ψ')}` of the base `χ`
  (`DynamicCommonLeviCompact.compactFamily`), in the unramified function field
  of the centralizer scheme of `χ`.

The theorem `conditionalCanonicalRationalScalar_change_eq_pairComposite` shows
that the first is the transport of the second along
`parameterChangeIso χ ψ hψ`, for any continuations `p`, `q` of the two pair
families and any compact vector `v` with a linear form `ℓ` such that
`ℓ v = 1`. The canonical data of `ψ` (forward and reverse continuations,
their convergence regions and an open irreducibility locus) are arbitrary
inputs, as in the canonical scalar itself. This is the identification used in
Waldspurger, *La formule de Plancherel pour les groupes p-adiques*, IV.3 (1)
(printed pp. 285–286): the normalization `j` depends only on the Levi, here
read on the literal Levi of another cocharacter.

## Proof

The private theorem `exists_pairContinuations_canonical` states the data of
`ψ` over an arbitrary parameter group scheme `L'`, Levi subgroup `M'` equal to
`M(F)`, and an arbitrary target pair `P₁ = M U₁` of the base `χ` with
`P₁ = P(ψ)⁻` and `U₁ = U(ψ)⁻`. It follows the proof of
`conditionalDynamicCommonLeviScalarAdmissible`
(`DynamicCommonLeviScalarAdmissibleProof`). After substituting these
equalities, the Levi identification becomes the identity and the
representation becomes `X`. The continuations of `ψ`, read back along the
parameter isomorphism (`inverseTransportContinuation`), continue the two
compact families of the base `χ`. Their extracted fraction transports to the
canonical scalar of `ψ` by
`standardInductionCompositeCanonicalRationalScalar_eq_extraction` and
`continuedCompositeRationalScalar_transport`.

The public theorem instantiates `L'` with the centralizer scheme of `ψ`,
`M'` with `Z_G(ψ)(F)`, the Levi identification with `leviChange`, and the
target pair with the literal decomposition of `P(ψ')` over `M(F)`. With these
choices the families are definitionally the compact pair families of
`DynamicCommonLeviCompact`. The given continuations `p`, `q` replace the
transported ones by
`continuedCompositeRationalScalar_continuation_independent`.
