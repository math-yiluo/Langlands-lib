# Proof of the local factorization reduction

`commonLeviRegularizedWeakLocalFactorizationReduction` proves
`CommonLeviRegularizedWeakLocalFactorizationReductionStatement`. The proof uses
the neighbourhood `N₀` and the positive cutoff `ε₀` supplied by
`CommonLeviRegularizedWeakPoleDataStatement` at the chosen orbit point. It gives
the common-Levi Weyl quotient a `Fintype` instance via finiteness of the relative
Weyl group, so the Weyl conjugacy sum is the finite sum in
`exists_zeta_factorization_of_poleData`.

The proof applies this lemma with the orbit measure
`GlobalSynthesis.componentOrbitMeasure`, the regularized inner integral
`commonLeviRegularizedWeakInner`, and the density-free Weyl term
`commonLeviRegularizedWeakIntertwiningTerm` for the supplied lifts. From the
simultaneous almost-everywhere pole data it extracts nonvanishing of the
unshifted factors, the density identity, and the identity for the pole-cleared
terms. The expansion premise holds for all positive parameters at almost every
orbit point, so it applies to every `ε ∈ ]0, ε₀[` on the same set. The limit
premise specifies the normalized Weyl coefficient sum on `N₀` almost everywhere.

The lemma constructs
`ζ_s(ω, ε) = ∏_j (ℓ_j(ω) / f_{s,j}(ω, ε)) ^ e_j` and `y_s(ω, ε) = h(ω) g_s(ω, ε)`.
The ratio bound controls `ζ_s`. Continuity and equality of the shifted and
unshifted factors at zero give its right limit of one where the unshifted
factors are nonzero. Cancellation gives `ζ_s y_s` equal to the density-weighted
Weyl term for positive parameters. The right limit of the sum of these products
is both the sum of the values `y_s(ω, 0)` and the normalized Weyl coefficient sum.
`Fintype.equivFin` gives the indexing required by the conclusion.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), Proposition VI.4.1(ii),
printed pp. 312–313 (PDF pp. 78–79). The source is registered as
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
