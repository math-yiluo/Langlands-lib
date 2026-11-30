# Regularity of the weighted c-family on the unitary orbit

`weightedCRegularityBorel` proves `WeightedCRegularityBorelStatement` from
`RationalWeakExpansionTargets`. The theorem uses the original Borel Haar
quotient by the inducing split center. The field and the representation
carrier have independent universes.

The proof applies `weightedCRegularityFromInputs` with
`cDomainInteriorNonempty`, `weightedCContinuationPoles` and `weightedCUnitaryBound`
for each Weyl index. The reduction uses the first result to obtain a nonempty
interior for the weighted convergence domain. It applies the pole presentation
and the cleared bound to construct a rational extension whose denominator
is nonzero on the entire unitary parameter group. The pole presentation and
bound use the target's weighted c-family with its common compact normalization.

The source is Corollary V.2.3, printed p. 294, with the bound in Lemma V.2.2,
printed pp. 293–294, and compact normalization in I.1, printed pp. 240–241.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333.
Registered as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
