# Lifting a compact Cartan through a finite central cover

Let $p:H\to G$ be a finite central covering of linear real reductive groups
such that $p^{-1}(K_G)=K_H$ for their chosen maximal compact subgroups.
For each compact Cartan subalgebra $\mathfrak t$ of $G$ there is a compact
Cartan subalgebra $\mathfrak s$ of $H$ and a real linear equivalence
$e:\mathfrak s\to\mathfrak t$ such that
$$p(\exp_H X)=\exp_G(eX)\qquad(X\in\mathfrak s).$$
The conclusion packages this identity and the two covering hypotheses as
`IsCompactCartanCover`. Both ambient algebras are in universe `u` and both
groups are in universe `v`. Neither group needs to be connected.

This is the Lie algebra transport used in the covering step of Knapp
(1986), Theorem 9.20, printed pp. 310–311. There the group is connected
and semisimple, and the argument passes to a cover inside a simply
connected complexification. Borel–Wallach (2000), II.5.1 and the proof of
II.5.4, printed pp. 40–41, also use the real form and treat a compact
central torus separately. The formulation here is internal. It isolates
the transport common to such coverings, since the differential identifies
the Lie algebras, and the preimage condition identifies the directions
whose one-parameter subgroups lie in the maximal compacts. It assumes
the given cover and makes no assertion about the integrality of weights.
