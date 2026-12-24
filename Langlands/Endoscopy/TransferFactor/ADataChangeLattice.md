# The signed permutation lattice

This module implements the lattice $X_O$ of Langlands and Shelstad,
*On the definition of transfer factors* (1987), Lemma 3.2.D, using functions
on a finite set of roots. A `Gauge` selects one positive member of each
opposite pair in a Galois-stable set $R$ closed under negation.

`Gauge.signed R` consists of odd integer-valued functions supported on $R$.
Restriction to $R$ embeds it in a finite product of copies of $\mathbb Z$,
which proves finite generation. To a root $x$ attach the vector
$e_x=\mathbf 1_x-\mathbf 1_{-x}$. Then $e_{-x}=-e_x$ and Galois acts by
$\sigma e_x=e_{\sigma x}$. The action has open kernel if the action on the
ambient lattice does. Every signed function $f$ expands as
$\sum_{x>0} f(x)e_x$. Thus an odd family $y_x$ determines an additive map
$e_x\mapsto y_x$, equivariant whenever the family is equivariant.

For a single orbit containing both signs all $e_x$ have a common image $w$
in coinvariants. Negation gives $2w=0$, and the expansion implies that every
nonzero coinvariant equals $w$. `Gauge.coinvariant` proves this conclusion
also after any equivariant additive identification of lattices.

`Gauge.realize` applies `TorusGaloisCocharacterRealizationStatement` to the
signed lattice and the map to the given cocharacter lattice. It produces a
torus $S$ and a morphism $S\to T$ carrying each of the indicated cocharacters
to $y_x$. This gives a concrete morphism for functoriality of local duality.
