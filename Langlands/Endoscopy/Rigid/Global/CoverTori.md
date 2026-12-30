# The covering torus and the quotient by the derived center

In the proof of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), Proposition 4.4.1, the cocycle on the preimage of the centralizer torus maps both to the simply connected group and to the centralizer torus in the original group. This module constructs the underlying diagram over a field of characteristic zero for any maximal torus $S$ of $G$.

`CoverDiagram.groupPair` uses the fppf quotient of $G$ by $Z_{\rm der}$, the center of its derived subgroup. The central inclusion is closed by the finite type monomorphism theorem. Reductivity of the quotient and the description of its geometric points give `groupPair_valid`.

`withCover` uses the prescribed torus $S$ and the derived cover of the diagram. Its full preimage $S_{\rm sc}$ is a maximal torus in $G_{\rm sc}$. The maps to the two quotient groups factor through maximal tori there. Applying `CompatibleChoices.torusPair` gives `scTorusPair` and `groupTorusPair`, with finite subgroups $Z_{\rm sc}$ and $Z_{\rm der}$ respectively. Their quotient tori realize $S_{\rm ad}$ and $S/Z_{\rm der}$.

`torus_square` shows that $S_{\rm sc}\to S$ induces the specified map of centers. After composing with the monomorphism $S\to G$, this is the center square of the cover diagram. To construct `quotientTorusMap`, the general lemma `exists_quotient_torus_map` descends the composite with the target quotient along the source quotient. The square on the finite subgroups shows that this composite kills the full scheme kernel. Fppf descent therefore supplies the morphism of quotient tori, and `quotientTorusMap_comp` records its commuting square.
