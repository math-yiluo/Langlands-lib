# Comparing the Springer condition with a Lie lattice

Let $D$ be a Springer datum for a group scheme $U$ over $k[[t]]$, with $k$
a field. Let $M$ be an integral model over the valuation ring of a valued
field $F$ for an affine group scheme $G$ over $F$. Fix a multiplicative
identification $p$ of $G(F)$ with the loops of $U$ at $k$, and a vector
$x\in\operatorname{Lie}(G)(F)$.

`SpringerLieComparison D M p x` gives isomorphisms of the two discs and of
the punctures compatible with the maps to the discs. Over the disc
isomorphism it supplies a map of the underlying ambient schemes to the
model and a universally closed map from the space $D.V$ of fields to the
model's Lie vector scheme. These maps must intertwine the action with the
adjoint action on every test scheme. On the puncture the first map takes
$p(g)$ to `groupPoint M g`, and the second takes the reference section to
`liePoint M x`, both pulled back along the puncture isomorphism.

Under these hypotheses `integral_iff` proves

$$
 D.\mathrm{IntegralOrbit}(p(g))\quad\Longleftrightarrow\quad
 \operatorname{Ad}(g^{-1})x\in\operatorname{Lie}(M)(\mathcal O_F),
$$

where the right side denotes membership in the image lattice. The proof
uses `translateField` to express translation of the reference value on the
puncture. `integralOrbit_iff_extends`, also valid over a coefficient field
extension, forgets the base in the extension problem by `extends_iff`.
The equation `square` follows from the structure morphism of the puncture
and the identity on the disc at its own coefficient ring. Equivariance,
naturality of the action and `liePoint_smul` identify the image of a
translate in `translate`. Apply this to $g^{-1}$. The valuative criterion
in `extends_comp` detects extension after the universally closed map of
fields. `extends_square` transports extensions in both directions along
the disc isomorphism, and `lattice_iff_extends` gives the result.
