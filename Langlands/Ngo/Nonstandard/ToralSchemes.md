# The square of split toral quotients

`Langlands.Ngo.Nonstandard.ToralSchemeComparisonStatement` gives the affine split part of [Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Lemma 1.12.6, pp. 24–25. Compare [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Proposition 17.5 and the following discriminant identification, p. 173.

Let `ψ : Isogeny A B` be a rational pairing and $R$ a commutative ring in the same universe as the two character lattices. Write $P_A,C_A$ and $P_B,C_B$ for the [toral algebras and invariant rings](ToralComparison.md) over $R$. Relative spectrum reverses the arrows of $R$-algebra isomorphisms $t:P_B\to P_A$ and $c:C_B\to C_A$. The module defines

* `cartanIso A B t` as $\tau:\mathfrak t_A\simeq\mathfrak t_B$ on the spectra of the toral algebras,
* `characteristicIso A B c` as $\nu:\mathfrak c_A\simeq\mathfrak c_B$ on the spectra of their invariant rings.

Both are isomorphisms over $\operatorname{Spec} R$. The two maps $\pi_A,\pi_B$ from Cartan space to characteristic space are `toralCover`, induced by inclusion of invariants.

When `firstIndex ψ` and `secondIndex ψ` are units in $R$, the statement asserts the existence of $t,c$ satisfying `IdentifiesLinear ψ t` and `RestrictsToInvariants A B t c` such that
$$
 \pi_B\circ\tau=\nu\circ\pi_A,
 \qquad
 2\in R^\times\ \Longrightarrow\
 \nu^{-1}(\mathfrak c_B^{\rm reg})=\mathfrak c_A^{\rm reg}.
$$
The regular opens are `toralRegular`, the basic opens of the root products on the two quotients. The square is dual to the restriction identity. For the open equality it suffices that the two root products correspond up to a scalar unit as in `ToralDiscriminantStatement`. The square itself requires only the two index assumptions. The statement stops before descent to paired forms.
