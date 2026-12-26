# Stable descent at the connected centralizer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.3.2, pp. 788–789, defines an auxiliary distribution for a quasi-split
inner triplet and a stable parameter $\mathcal X$. We work in fixed Haar
coordinates, taking the same measure on the split components when elliptic.
As in VII.1.9, $V$ contains the ramified places in the intended application.

## Geometric data

`CentralizerData` chooses a rational semisimple $\epsilon$ with parameter
$\mathcal X$, and another coefficient system with a quasi-split inner
occurrence for the ordinary group $G_\epsilon$. `CentralizerModel` requires
trivial twist and cocycle there and an isomorphism over $F$ onto the identity
component of $Z_G(\epsilon)$. Composing with the two inclusions gives the
map into $G$. `Elliptic` asks that a maximal split central torus of the
centralizer remain a maximal split central torus in $G$. This is the split
component formulation of VII.1.2 (5), p. 756, for an inner twist.

`FixedXi` consists of Galois-fixed cosets of the geometric points of
$G_\epsilon$ in the geometric points of $Z_G(\epsilon)$. Finiteness is
supplied. With the two supplied `Coefficient.CentreModel` realizations,
`factor` is
$$
 |\Xi_\epsilon^{\Gamma_F}|\,\tau(G)\,\tau(G_\epsilon)^{-1}.
$$
We use the dual centre of each respective group in its $\tau$ as in VI.5.1.

## Descent on tests

`Rows` gives a nontrivial filter on the stable orbital indices for the
centralizer, a map into the ambient indices, and point labels. The source
points tend to $1$ and the target points eventually have coordinates
$x\epsilon$ at each place in $V$. For each stable test $f$, `Rows.Descends`
requires the germ identity
$$
 S^{G_\epsilon}(x,Lf)=S^{\tilde G}(x\epsilon,f).
$$
The orbital rows are those of the input systems. Their interpretation as
regular orbital integrals at the labels with common centralizer measures
is external. The formal condition is equality of row evaluations eventually
on the given filter. This uses the characterization on p. 788 and assumes
a linear representative of descent on the stable test quotients. It does
not construct the neighborhood isomorphism of I.4.8.

`unipotent` takes the centralizer's `SA` at the parameter of $1$, as in
VII.3.1, p. 788. `stableUnipotent` evaluates this on the fixed linear lift
of stable tests. Its interpretation independently of the lift requires
stability on the centralizer. `evaluate` first projects an ordinary test
to its stable class, applies $L$, then evaluates `stableUnipotent` and
multiplies by `factor`. `auxiliary` uses the chosen descent in this formula
when elliptic and `GoodLevel` holds. It is zero otherwise, including the
extension by zero beyond $S(\mathcal X)\subseteq V$.

## Statement

`CentralizerDescentStatement` isolates (3) on p. 789 and two consequences
of the definition. The auxiliary distribution is stable and vanishes in
either excluded case. If `stableUnipotent` annihilates all tests with
zero germ on the specified filter, any other linear representative of the
same descent gives the same `evaluate`. This is the germ argument for
independence of the neighborhood. The statement takes that support
hypothesis explicitly. It does not compare choices of $\epsilon$, lifts,
filters or hyperspecial spaces, or assert the equality on p. 790.
