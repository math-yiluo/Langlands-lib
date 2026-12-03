# Reduction of tame Moy–Prasad descent to fixed-point descent

## Statement

`Langlands.Geometry.Building.MoyPrasadTameDescentReductionStatement.{u}` states the implication from `FixedPointMoyPrasadStatement.{u}` to `MoyPrasadTameDescentStatement.{u}`, both in the module `Langlands.Geometry.Building.TameDescent.MoyPrasadDescent`. The premise is KP Proposition 12.8.5 over the maximal unramified field \(K=F^{ur}\), for a finite cyclic group of order prime to the residue characteristic acting on a group \(H\) with fixed points \(G\). The conclusion is KP Proposition 12.9.4: for a finite tamely ramified extension \(L/K\), the Moy–Prasad groups of \(G\) descend from those of \(H=R_{L/K}(G_L)\) under the action of \(\operatorname{Gal}(L/K)\), together with the smooth-model clause.

The implication is derived from the proof of Proposition 12.9.4, which verifies the hypotheses of Proposition 12.8.5 for \(R_{L/K}(G_L)\) and then applies it. See Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), printed pp. 462–465 (PDF pp. 493–496), and the authors' corrections of 1 November 2024, p. 48.

## Proof

`moyPrasadTameDescentReduction` is `moyPrasadTameDescent_of_fixedPointMoyPrasad`. That theorem applies Proposition 12.8.5 to the group \(H=R_{L/K}(G_L)\) (`tameWeilGroup`). The comparison uses the valuation of the maximal unramified field \(K\) throughout.

The Galois group is cyclic by the Kummer description of a tame extension (`isCyclic_of_isTamelyRamified` in `Langlands.Geometry.Building.TorusFiltration.TameGalois`). Its order equals the degree, which is prime to the residue characteristic. Connected reductivity of \(R_{L/K}(G_L)\) follows from `isConnectedReductive_baseChanged` and `isConnectedReductive_weilRestriction`.

For the centrality hypothesis, scalar extension carries each point of a central split torus into the center over the extension field. The multiplicative Weil point comparison then gives commutation over the base field. The product of the split torus and the Weil restriction has dense rational points by connected reductivity and unirationality. Its commutator morphism is therefore trivial, which gives scheme-theoretic centrality.

`MaximalUnramified.BuildingData.depthTorusFiltration_comap_eq_of_ord` extends an ordinary-depth preimage equality to all positive depths. At a positive strict depth, any two ordinary terms above its real part are contained in the term indexed by the smaller depth. Membership in the resulting directed supremum is membership in some ordinary term. At infinite depth both filtrations are trivial, and injectivity gives the equality of preimages.

The maximal split torus in \(H\), after conjugation by the supplied point \(h\), is stable under the coefficient action. The proof obtains its induced automorphisms from the fixed-point inclusion and the torus centralizer comparison (`exists_splitTorusIso_of_fixedPoints`). Conjugation also identifies its root set with that of the split torus in the given building data. The evaluated torus map into \(G_L\) factors through \(Z_G(S)_L\), the extended centralizer of the original maximal split torus. The image and fiber results for Weil root restriction give surjectivity onto the roots of \(S\) (`weilRoots_image_restrict` in `Langlands.Geometry.Building.TameDescent.WeilRootRestriction`) and transitivity of \(\operatorname{Gal}(L/K)\) on each fiber (`weilRoots_fiber_transitive` in `Langlands.Geometry.Building.TameDescent.WeilRootFibers`).

The ordinary-depth preimage equality comes from the positive-depth filtration comparison for the two torus centralizers using the norm and the tame degree (`weilTorusFiltration_comap_eq` in `Langlands.Geometry.Building.TameDescent.WeilTorusFiltration`). Applying Proposition 12.8.5 with the resulting equality at \(f(0)\) gives stability and fixed-point descent for the point subgroups. The same application gives the smooth-model clause under finiteness of \(f\) on the relative roots and zero.
