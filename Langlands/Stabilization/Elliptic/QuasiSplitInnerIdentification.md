# A quasi-split inner form of a connected reductive group

`QuasiSplitInnerIdentificationStatement` says: for every field $F$ and every group scheme $G$ over $\operatorname{Spec} F$ that is connected reductive (`IsConnectedReductive G`), there is a group scheme $J$ over $\operatorname{Spec} F$ such that

* $J$ is quasi-split (`IsQuasiSplit J`, `Langlands/GroupScheme/Reductive/QuasiSplit.lean`): $J$ is connected reductive and has a subgroup $B \to J$ defined over $F$ that is a Borel subgroup and is still a Borel subgroup after base change to the algebraic closure (`IsGeometricBorelSubgroup`); and
* there is an inner identification `InnerIdentification J G`.

The field $F$ is arbitrary: it need not be a number field, and its characteristic and perfectness are not restricted.

Write $\bar F$ for `AlgebraicClosure F` and $\Gamma = \operatorname{Gal}(\bar F/F)$ for the group of $F$-automorphisms of $\bar F$. An `InnerIdentification J G` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`) consists of

* `ψ`, a `LocalGroupIso J G U` with $U = \operatorname{Spec} \bar F$ regarded as a scheme over $\operatorname{Spec} F$: for every $F$-scheme $Z$ with a morphism $Z \to \operatorname{Spec} \bar F$, a group isomorphism $J(Z) \cong G(Z)$, natural in $Z$. By the Yoneda lemma this is an isomorphism $\psi : J_{\bar F} \to G_{\bar F}$ of group schemes over $\bar F$;
* `inner`: for every $\sigma \in \Gamma$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$, where $\sigma$ acts on $\bar F$-points through its action on $\bar F$.

## Source

Conrad, *Reductive group schemes* (SGA3 summer school notes, 2014) (`conrad-2014-reductive-group-schemes`), Proposition 7.2.11 (p. 258): for a non-empty scheme $S$, a split reductive $S$-group $(G_0, T_0, M)$ with root datum $R$ and a reductive $S$-group $G$ whose geometric fibres have root datum $R$, there is a quasi-split inner form $G'$ of $G$ (with further properties not used here). Over $S = \operatorname{Spec} F$ the hypothesis holds for every connected reductive $G$: take for $R$ the root datum of $G_{\bar F}$ and for $G_0$ the split reductive group with this root datum. Conrad defines the inner forms of a group $G$ over a field $k$ (pp. 250 and 252) as the $k$-forms of $G$ obtained by twisting by $1$-cocycles valued in $(G/Z_G)(k_s)$, and calls a reductive group quasi-split when it has a Borel subgroup over the base (Definition 5.2.10).

From an inner form to the data of `InnerIdentification`: if $J$ is the twist of $G$ by a $1$-cocycle $c$ of $\operatorname{Gal}(k_s/F)$ with values in $(G/Z_G)(k_s)$, where $k_s$ is the separable closure of $F$ in $\bar F$, there is an isomorphism $\varphi : J_{k_s} \to G_{k_s}$ such that, for each $\tau \in \operatorname{Gal}(k_s/F)$, the automorphism $\tau \circ \varphi \circ \tau^{-1} \circ \varphi^{-1}$ of $G_{k_s}$ is the inner automorphism given by an element of $(G/Z_G)(k_s)$ obtained from $c_\tau$ (namely $c_\tau^{-1}$ when the twisted Galois action is $\operatorname{Int}(c_\tau) \circ \tau$). Let $\psi$ be the base change of $\varphi$ to $\bar F$. Every $\sigma \in \Gamma$ restricts to an element of $\operatorname{Gal}(k_s/F)$. The corresponding element of $(G/Z_G)(\bar F)$ lifts to some $u \in G(\bar F)$, because $G(\bar F) \to (G/Z_G)(\bar F)$ is surjective for the algebraically closed field $\bar F$. Then $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$. Since being an inner form is a symmetric relation, $G$ is an inner form of $J$, and the identification is written from the quasi-split group $J$ to $G$.

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), §9.3 (printed p. 392), chooses an inner twisting $\psi : G_0 \to G$ with $G_0$ quasi-split over $F$, for a connected reductive group $G$ over a number field $F$. The statement asserts that such a choice exists, over any field. The structure `RegularSetting` in `Langlands/Stabilization/Elliptic/RegularInnerForm.lean` contains such a pair $(J, e)$, and the first clause of `RegularInnerFormStatement` asks for a `RegularSetting`.

## Adaptation

The statement does not quote either source. Kottwitz's inner twisting is an isomorphism over $\bar F$ whose Galois conjugates differ from it by inner automorphisms. `InnerIdentification` gives the isomorphism through its points over $\bar F$-schemes, and states the inner condition on $\bar F$-points with an explicit element $u \in G(\bar F)$. For the connected reductive groups considered here this is the same notion: every inner automorphism of $G_{\bar F}$ is conjugation by an element of $G(\bar F)$, and the $\bar F$-points of the smooth group $G_{\bar F}$ are dense in it, so the identity on $\bar F$-points determines the automorphisms.

This file states the assertion and does not prove it.
