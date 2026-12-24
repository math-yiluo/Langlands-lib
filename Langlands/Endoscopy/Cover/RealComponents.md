# Components of the real pseudo-fundamental group

`Langlands.Endoscopy.Cover.RealComponentsStatement` is the component group assertion of T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.9.1 on p. 42, with the completion map of Appendix A, Lemma A.4 on p. 73.

Take an integral module $M$ for the discrete two-element group $\Gamma$, whose nontrivial element is specified by `RealConjugation`. For the real group application $M$ is Borovoi's algebraic fundamental group with its Galois action, so the discrete real group of periods is $A=M_\Gamma$ in the sign convention of (2.9.1). Let $K$ be the Pontryagin dual of the discrete group of normalized two-cocycles with values in $\operatorname{Hom}(M,\mathbb C^\times)$. The map `realEmbedding` takes a period to the functional evaluating each cocycle at the nonidentity pair and then on the period, followed by projection to the unit circle.

`periodComponents` projects this functional to $K/K^\circ$, the quotient by the connected component of the identity with its quotient topology. `CompletesPeriods` asserts that there is a unique topological group isomorphism
$$\widehat A_{\rm prof}\xrightarrow{\sim}K/K^\circ$$
whose composite with the canonical map from $A$ is `periodComponents`. Here `ProfiniteGrp.ProfiniteCompletion.completion` is the inverse limit over finite-index normal subgroups.

The statement asserts this completion property for every such module. For $M$ finitely generated over $\mathbb Z$ it also asserts injectivity of the map from $A$ to the component group. This separates the role of finite generation in residual finiteness from the completion argument using finite characters.
