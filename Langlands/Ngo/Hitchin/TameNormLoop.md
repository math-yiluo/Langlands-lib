# From a tame norm to the class of a modification

`Langlands.Ngo.Hitchin.TameNormLoopStatement` is a derived comparison for the passage from the local calculation to the component formula of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3 and §5.5. It uses the order and leading coefficient description `tameRepresents` and the point modification in `DiscParameterStatement`.

## Geometric data

Over an algebraically closed field take a finite flat locally finitely presented map of smooth integral curves from a proper curve to a separated geometrically connected curve. At a point of the support on the base choose a disc, a closed point above its centre and a parameter loop `u` for the restriction of units `J` cutting out that point. The power coordinates on `B` and the basis of the lattice `N` give a column for each cocharacter. The groups `J`, `B`, `G` and `H` are smooth affine commutative group schemes on the base curve.

Use maps `i` from `G` to the support group `K`, `j` from `G` to the comparison group `H`, and `q` from `B` to `H`. Assume that `j` induces an injection on Picard components. A homomorphism `f` from `N` to the components for `G` must give, after applying `j`, the image under `q` of the component of the indicated lattice degree.

## Local hypotheses and conclusion

Take tame coordinates on a finite extension of the Laurent series field and a rotation by a generator. A finite group indexes the sheets. An element `h` of order the extension degree rotates the sheet values `a` by this field automorphism. The identity value has order one, and the values outside the cyclic subgroup have order zero. A character endomorphism `s` has period dividing the degree. It preserves the pairing `e` with the cocharacters when they are acted on by `α h`.

Assume a multiplicative evaluation of loops of `H` on the free character lattice. On the image under `q` of each column at `u`, its value is the product over sheets with exponents obtained by pairing against the translated cocharacter. Loops evaluating to `tameNeutral` must extend over the disc. A class map `val` on loops of `K` takes values in cocharacter coinvariants for an action `ρ`. Whenever a cocharacter lifts the class of a loop pushed along `i`, its pairing must represent the evaluation of the loop pushed along `j` in the sense of `tameRepresents`.

Then `d.ComputesLoopClasses i ρ val f` holds. For each modification by a loop of `G`, the component equals `f` of **any** lift of its local class. The comparison uses that a column with that lift has the same order and the same leading coefficient on the kernel of the character sum. Their quotient therefore extends in `H`, so the point modification computes the desired component after `j`. The hypotheses leave the construction of the local data and the degree formula in the common model separate.
