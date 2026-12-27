# Cocharacter localization for a sign lattice

This computes the obstruction of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.7, Corollary
3.7.4 (p. 47), in the ordinary rank-one case at the level of cocharacters.
`SignLattice` supplies an additive coordinate in $\mathbb Z$, the full
inner lattice and an action by signs. `NegatesAt` means that the stabilizer
of the position contains an element acting by negation.

Reduction modulo two is invariant under the action. Thus it descends to
the full augmentation quotient (`parity`), then by precomposition with
`toFull` defines `localParity` on each stabilizer quotient. Its restriction
to torsion is `torsionParity`.

If a stabilizer element acts by negation, every class in its quotient is
killed by two. A coefficient with zero parity is twice another coefficient,
so parity is injective on this quotient. Lifting any residue to an integer
and then to a coefficient gives surjectivity on torsion. If no stabilizer
element acts by negation, the stabilizer acts trivially and `invariant_zero`
with the identity endomorphism gives vanishing of local torsion. The Lean
torsion vanishing and injectivity statements use an explicit torsion-free
instance for the coefficient lattice.

`parities` records the local parities of a global torsion class. If one
position satisfies `NegatesAt`, the stabilizer there realizes the full
coefficient action. Hence [localization injectivity](LocalizationInjective.md)
and local parity injectivity give `parities_injective`. Finally,
`sum_parities` applies parity to the vanishing of the global sum obstruction
on a localized family, using any finite set containing its support.
