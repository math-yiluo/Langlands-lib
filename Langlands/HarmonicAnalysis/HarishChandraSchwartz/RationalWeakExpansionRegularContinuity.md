# The regular-point weak expansion from a dense open set of twists

This module states one proposition. It recovers the unweighted regular-point weak expansion
(Proposition V.1.1) at every regular unitary twist from the same identity at the regular twists
in an open dense set. The setting and notation are those of
`RationalWeakExpansionRegularPointInputs` and `RationalWeakExpansionRegularOnPredicate`. This
file states the proposition and does not prove it.

## Statement

**`UnweightedRegularPointIdentityContinuityStatement`** (explicit arguments
`hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG hA R PM`, the arguments of
`UnweightedRegularPointIdentityStatement`; the instance argument `[BorelSpace (M(F)/C_M)]` is
bound explicitly, as there). For every predicate `Q : unitaryUnramifiedCharacters νM → Prop`
on the unitary unramified characters of the standard Levi `M(F)`:

- if some open dense set `U` of unitary unramified characters satisfies `Q χ` for all `χ ∈ U`,
- and `UnweightedRegularPointIdentityOnStatement … Q` holds (the regular-point identity at the
  regular twists `χ` with `Q χ`),

then `UnweightedRegularPointIdentityStatement` holds. That is, under the premises of that
statement (`I'` proper, `IsSpecialVertexCompact ν hi K`, `LiftsInCompact R` and
`SourceCompactNormalization …`), for every `χ ∈ regularUnitaryTwists i ν I π.obj`, every family
of extensions `C s : CExtensionAt … (PM s) χ`, every section `q ∈ C^∞(O, P)` and every
`m' ∈ M'(F)`:

`rationalOrbitWeakConstantTerm … q (orbitMap χ) (leviRationalPointHomeomorph i ν I' m')
  = Σ_s lowerCompactCoefficient … (PM s) χ ((C s).value (sectionCompactPicture … q χ)) m'`.

## Mathematical origin

In Waldspurger's proof of Proposition V.1.1 (printed pp. 289–292), the operators
`c_{P'|P}(s, ω)` are regular at every `G`-regular unitary point by Proposition IV.2.2(ii)
(printed p. 284, proof printed p. 285). This proposition replaces that input by two weaker ones:

1. the identity at the regular twists satisfying a predicate `Q`. Here `Q` is arbitrary: the
   proposition only requires that the restricted identity be supplied for `Q` and that `Q` hold
   on an open dense set of twists. For example, `Q χ` can be the condition
   `∀ s, CFactorRegularAt … χ` of `RationalWeakExpansionCFactorRegular`. By
   `exists_dense_cFactorRegularAt_forall`, it holds on an open dense set as soon as, for every
   Weyl index `s`, the joint convergence domain `cDomain … (R.normalizer s) (R.levi_le s) K hK π.obj`
   has nonempty interior. In the square-integrable setting with a special vertex compact `K`
   these interiors are nonempty by `cDomainInteriorNonempty` (module
   `RationalWeakExpansionJointDomainProof`);
2. continuity in the twist. Both sides of the identity are continuous in `χ` near a regular
   point `χ₀` at which given extensions `C s` are regular. The left side is continuous because
   the weak constant term is continuous on the orbit. On the right side, the denominator of
   `C s` does not vanish near `χ₀`, the numerator is polynomial in the twist, the compact
   picture of `q` is a finite combination of smooth functions of the twist, and the lower
   coefficient of a fixed compact picture is continuous in the twist.

Since the regular twists are dense (`regularUnitaryTwistDense`), `χ₀` lies in the closure of
the set of regular twists in `U` near which both sides agree. Two functions that are continuous
at `χ₀` and agree on such a set agree at `χ₀`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234): Proposition IV.2.2, printed p. 284 (PDF p. 50), with its proof on printed p. 285 (PDF p. 51); the definition
of `c_{P'|P}(s, ω)` and Proposition V.1.1 with its proof, printed pp. 288–292.
