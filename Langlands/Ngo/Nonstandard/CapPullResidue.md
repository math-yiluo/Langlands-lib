# Pulling back cap operators along algebraic residue extensions

Let $g:Y\to X$ be a morphism of schemes. Suppose the map $\kappa(g y)\to\kappa(y)$ is integral, which for a field extension means algebraic. `capSections.residueIso` compares the geometric fibre at $g y$ with the geometric fibre at $y$ after pulling back along $g$. This choice of comparison can depend on a prolongation of the field map.

An algebraic closure of $\kappa(y)$ is also an algebraic closure of $\kappa(g y)$. Choose an isomorphism of closures over the smaller field. Naturality of the maps from spectra of residue fields shows that the induced isomorphism of geometric points lies over $X$. Thus `pointIso_pullsGerms` gives `residueIso_pullsGerms` for the chosen comparison.

For the cap action considered in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.6–7.4.9 and Proposition 7.7.4, `derivedCap.HasCapLiftsAt.equivariant_of_residue` applies the germ comparison to the criterion `equivariant_of_germs`. On Noetherian spaces it supplies equivariant local representatives at $x=g y$ given the lifting property at $y$, an open immersion or preservation of the heart and simple boundary condition, and a derived action commuting with the specified symmetries that realizes the exterior generators on the stalk at $x$.
