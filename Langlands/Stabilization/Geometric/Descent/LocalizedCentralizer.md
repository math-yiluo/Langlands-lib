# Localization of a full centralizer

Arthur, *A stable trace formula II. Global descent formulas*, §2, p. 25,
(2.8), uses the preimage of the connected centralizer under the central
quotient. Here the quotient is the identity. The following compatibility
of the global and local presentations follows from base change of group
schemes.

Let $l$ identify the extension of a component $C$ over a field $F$ with
$D$ over an extension field $K$, both in characteristic zero. For a
homomorphism $j:M\to C.G$, `ComponentLocalization.extendHom` composes
$j_K$ with the given identification. If $j$ represents the full centralizer
of $x$, `centralizer_represents` proves that this composite represents the
full centralizer of the image of $x$. Indeed, the point centralizer commutes
with base change, and rational extension of $x$ is base change of its
section. Transport along the identification gives the claim on all test
schemes.

If $M$ is connected reductive, `centralizer_reductive` applies
`connectedReductiveFieldExtensionStatement` and uniqueness of the
representing object. Thus the local full centralizer agrees with its
identity component. If $M$ itself comes from a component with localization
$m$, `represents_descendant` shows that `m.mapHom l j` represents the
range of the local descendant inclusion. The proof precomposes by the
inverse of the source identification, preserving both monicity and range.
