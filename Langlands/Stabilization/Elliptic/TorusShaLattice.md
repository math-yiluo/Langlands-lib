# Cocharacters over a splitting field and over the algebraic closure

The module `Langlands.Stabilization.Elliptic.TorusShaLattice` compares the cocharacter
representation of $\operatorname{Gal}(K/F)$ over a finite Galois splitting field $K \subseteq \bar F$
of a torus $T$ (the Library's `TorusPointsTensorGalois.latticeRepresentation F K T`) with the
geometric cocharacter lattice `TorusLattice F T` of
[TorusShaDuality](TorusShaDuality.md), and records the naturality of this comparison in the torus.

`latticeEquiv` is the extension of cocharacters from $K$ to $\bar F$,
`cocharacterLattice.towerExtension`, which is bijective for a torus split by $K$
(`cocharacterLattice.towerExtension_bijective`). `latticeEquiv_galois` shows that it intertwines
the action of $\sigma \in \operatorname{Gal}(\bar F/F)$ on geometric cocharacters with the action of
its restriction to $K$ (`towerExtension_galois`), and `res_ker_le` deduces that automorphisms
trivial on $K$ act trivially on the geometric cocharacters.

## Naturality

`towerIsoOf_inv_naturality` shows that the tower isomorphisms of base change
`StarActionFiniteStage.towerIsoOf` are natural in the commutative group scheme (from the Library's
`baseChangeCompIso_hom_naturality`), and `towerExtension_comp` deduces that the extension of
cocharacters commutes with postcomposition by a morphism of tori $p : T \to D$. `postcomp` is
postcomposition with the base change of $p$ on cocharacters over a field $E$, and `latticeMap` is
the resulting morphism of representations of $\operatorname{Gal}(E/F)$; it is equivariant by the
Library's `cocharacterLattice.galoisRepresentation_postcompose` (`latticeMap_apply`).
By `latticeEquiv_latticeMap`, extending $p_K \circ \nu$ from $K$ to $\bar F$
gives the extension of $\nu$ followed by $p_{\bar F}$.
