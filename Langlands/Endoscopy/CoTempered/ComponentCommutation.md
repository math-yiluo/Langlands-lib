# Commutation with the product of the two outside actions

This is an algebraic criterion for applying the comparison of AGIKMS,
Appendix B.3, to full-group maps. It applies in particular to the
terminal functor with its signed extension from §§B.4–B.5.

Let $H$ have index two in $G$ with $\epsilon$ an involution outside $H$.
For full representations $\tau,\rho$ and an $H$-equivalence
$e\colon\tau|_H\to\rho|_H$, put

$$
  d_e=\rho(\epsilon)e\tau(\epsilon)e^{-1}.
$$

Each outside action conjugates $H$ by the same involution. Therefore
`IndexTwo.discrepancy` is an $H$-endomorphism of the target. If $e$
intertwines the two outside actions up to a scalar $z$, this endomorphism
is $z$ times the identity. This includes either quotient character.

For a second comparison $e'$ and a full-group map $f$ between the sources,
write $a=e'fe^{-1}$. Then

$$
 a\text{ intertwines }G \quad\Longleftrightarrow\quad a d_e=d_{e'} a.
$$

Indeed $a$ already intertwines $H$. Evaluate the displayed equality on
$e x$ and use the outside equivariance of $f$. This gives the required
outside equation on $e\tau(\epsilon)x$, which runs through the whole
space. `connectedMap_full_iff` also proves the converse by the same
calculation.

For a `TerminalComparison`, `fullEndomorphisms_iff` uses its naturality
square to identify $a$ with the prescribed `dualMap` on vectors. Thus
`FullEndomorphisms` is equivalent to stability under retracts together
with commutation of every transported endomorphism with $d_e$. This
allows for a product of the two outside actions that need not be scalar.

In particular, with stability under retracts, a commutative endomorphism
algebra on the restricted target suffices. `fullEndomorphisms_of_distinct`
derives this when that target has a finite splitting into pairwise
inequivalent irreducible representations of countable dimension. Each
off-diagonal entry vanishes by irreducibility. Each diagonal entry is
scalar by `countableDimensionalSchur`, so the operators commute on the
sum. This last hypothesis concerns the splitting on $H$. The criterion
does not determine which extension of a stable irreducible is assigned
to a particular label.
