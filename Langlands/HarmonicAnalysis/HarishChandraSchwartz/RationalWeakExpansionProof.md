# Pointwise weighted weak constant-term expansion

`weightedWeakExpansion` proves `WeightedWeakExpansionStatement` from
`RationalWeakExpansionTargets`, with exactly the statement's hypotheses. The
proof is one application of the reduction `weightedWeakExpansion_of_inputs`
(module `RationalWeakExpansionIdentityInputs`) to three theorems:

- `weightedCRegularityBorel` (module `RationalWeakExpansionRegularityProof`),
  the regularity of the weighted c-family, which proves
  `WeightedCRegularityBorelStatement`;
- `weightedCLowerSection` (module `RationalWeakExpansionLowerSectionProof`),
  the lower smooth sections with prescribed compact picture;
- `weightedWeakExpansionIdentity` (module `RationalWeakExpansionIdentityProof`),
  which proves `WeightedWeakExpansionIdentityStatement`, the weighted identity
  at every point of the unitary orbit.

The reduction chooses a rational extension for each Weyl index and a lower
smooth section with the prescribed compact picture. The pointwise identity
applies to those sections at every inducing-orbit point and every point of the
lower Levi. The same upper and lower density packages and common compact
normalization are used in all three inputs.

The source is Proposition V.1.1, stated on printed p. 289 with proof on
pp. 289–292, and the weighted formula in the proof of VI.3.1, printed p. 304,
which combines V.1.1 with Corollary V.2.3. Corollary V.2.3, printed p. 294,
supplies the regularity of the weighted c-family in that formula.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333.
Registered as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
