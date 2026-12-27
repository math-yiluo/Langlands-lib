# The exact parity condition for a sign lattice

For the sign lattice of [SignParity](SignParity.md), suppose some chosen
position has a stabilizer element acting by negation. Then localization
followed by parity identifies the global torsion group with the families
$b_v\in\mathbb Z/2$ having the following properties (`SignLattice.Allowed`).

* They vanish wherever the stabilizer acts trivially.
* They have finite support and sum to zero.

This gives the image calculation of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.7, Corollary
3.7.4 (p. 47), in this special cocharacter model, together with uniqueness.
The proof works directly with the orbit groups.

`allowed_parities` combines vanishing of local torsion at trivial actions,
finite support of localization and the sum calculation in `SignParity`.
For the converse, fix a place $a$ whose chosen position has a negative
stabilizer element. By `FullDecomposition.sectionAt`, putting a coefficient
at the chosen position over $v$ and subtracting it at the one over $a$
depends only on the local class at $v$. The divisor has degree zero. The
resulting linear map preserves torsion (`liftDifference`). At $w\ne a$
its localization is the original class if $w=v$ and zero otherwise.

In `existsUnique_parities`, choose local classes with the given parities
and add their lifts over a finite support bound. The resulting parities
agree away from $a$. Both sums are zero on the support bound enlarged by
$a$, which forces agreement at $a$ too. Injectivity in `SignParity` proves
uniqueness.
