# Proof of the scalar relation at a multiplicity-free packet

`Langlands.Endoscopy.Classification.traceScalar` proves [`TraceScalarStatement`](TraceScalar.md): the passage from the distributional local intertwining relation (A-LIR) to the scalar one (LIR) of Lemma 1.10.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10, at a multiplicity-free packet.

The argument is the source's, with one simplification. Because every fiber of the packet has one element, the coefficient of each character is compared directly with the sign, and the root-of-unity step of the source is not needed.

## Summands of a representation

The namespace `TraceScalarProof` first proves two facts about a decomposition `S : Summands ρ τ` whose summands `τ j` are admissible, irreducible and pairwise inequivalent.

- `eq_smul_inc`: every intertwining map $\iota\colon\tau_j\to\rho$ is a multiple of the inclusion `S.inc j`. Write $\iota(y)=\sum_k \mathrm{inc}_k(\mathrm{proj}_k(\iota y))$ (`S.total`). For $k\ne j$ the composite $\mathrm{proj}_k\circ\iota$ is an intertwining map between inequivalent irreducible admissible representations, so it vanishes by the second part of `Langlands.admissibleSchur`. For $k=j$ it is a scalar $\mu$ by `Langlands.admissibleSchur_scalarEndomorphism`. Hence $\iota=\mu\,\mathrm{inc}_j$.
- `exists_scalar`: an intertwining self-map $T$ of $\rho$ acts by one scalar $c$ on the image of every intertwining map from $\tau_j$. Apply `eq_smul_inc` to $T\circ\mathrm{inc}_j$ to get $T\circ\mathrm{inc}_j=c\,\mathrm{inc}_j$, and to an arbitrary $\iota=\mu\,\mathrm{inc}_j$.

## Labels and models

- `model_isIrreducible`: the chosen model of a class in `LocalGroup.Irr` is irreducible.
- `eq_of_equiv`: two classes whose models are equivalent are equal, by `SmoothRep.irreducibleIsoClass_eq_of_equiv`.
- `label_injective`: if the packet at `x` is multiplicity free, then the map $k=(i,b)\mapsto$ `N.label` of $b$ is injective on `N.Occ`. By `N.preserves` this label is the label of the packet occurrence `N.matchOcc k`. `N.matchOcc` is a bijection and the packet labels are injective.

So the summands that a splitting realizes in one induction are pairwise inequivalent, and `summand_scalar` applies `exists_scalar` to the self-map `R.selfMap p u c` on the induction from $c$, the class of the residual occurrence $i$. It produces scalars $c_u(k)$ such that the self-map multiplies the image of every intertwining map from the model of the summand $k$ by $c_u(k)$.

## Identifying the scalars

Fix a word $u$.

- `traceSum_eq_sum`: when the self-map acts by $c(k)$ on the inclusions of a splitting, `R.traceSum p u f` equals $\sum_{k} c(k)\,\Theta_{\mathrm{label}(k)}(f)$. This is `Summands.trace_scalar` applied to the induction of each residual occurrence, summed with `Fintype.sum_sigma`.
- `characters_eq_sum`: the packet sum $\sum_{j}\langle s_u,\pi_j\rangle\Theta_{\pi_j}(f)$ over the occurrences at `x` is reindexed by `N.matchOcc` into a sum over `N.Occ`. `N.preserves` identifies the labels.
- `coeff_eq_zero`: if $\sum_k g(k)\,\Theta_{\mathrm{label}(k)}=0$ on all tests, then $g=0$. The family of models indexed by `N.Occ` is enumerated by `Fintype.equivFin`. Its members are admissible, irreducible and pairwise inequivalent (by `label_injective` and `eq_of_equiv`). So `Langlands.Character.finiteFamilyLinearIndependence` applies, for the regular Haar measure of the group, and `Fintype.linearIndependent_iff` turns it into the vanishing of the coefficients.
- `scalar_eq_sign`: by the second clause of `Langlands.Endoscopy.Classification.localIntertwining`, `R.ALIR x` and `D.ECR2 x` give equality of the packet sum and `R.traceSum p u f` for all tests. With the two expressions above, the difference of the coefficients, $\langle s_u,\pi_{\mathrm{matchOcc}\,k}\rangle-c_u(k)$, satisfies the hypothesis of `coeff_eq_zero`. So $c_u(k)$ is the sign `B.sign x (N.matchOcc k) (p.component u)`.

## Conclusion

`acts_of_scalars` combines the scalar action from `summand_scalar` with `scalar_eq_sign` into `R.Acts p N`. `acts` chooses the scalars, and `traceScalar` unpacks the statement and the splitting and applies `acts`.
