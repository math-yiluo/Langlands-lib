# Proof of the outside level criterion

`unipotentOutside` proves `UnipotentOutsideStatement`: positive powers
of unipotent elements over a field of characteristic zero, the open
subgroup assertion at a finite place, and a sufficient condition for
passing the test on the rational element in Arthur, *A stable trace
formula I. General expansions*, §2, (2.6), pp. 28–30. The three parts
are proved in the three sections below.

## Cancellation on unipotent classes

In any rational matrix representation write the image of $x$ as $1+A$
with $A$ nilpotent. The truncated binomial formula shows that
$(1+A)^n-1$ is nilpotent. Thus every natural power is unipotent.
To cancel a positive power, choose one faithful matrix representation.
For two unipotent elements $x,y$, take a common bound on the nilpotence
indices in this representation. With that bound,
`unipotentMatrixPowerPolynomial` recovers either matrix from its $n$th
power by the same polynomial. Here the field has characteristic zero.
Faithfulness gives $x=y$ if $x^n=y^n$. Applying this to $gxg^{-1}$ and
$y$ shows that any conjugator of the powers also conjugates the original
elements. The converse follows by taking powers.

## Finding a conjugate in an open subgroup

At a finite place `unipotentBounded` puts $x$ in a compact subgroup
$L$. The identity is a cluster point of the natural powers of $x$ in
$L$. The preimage of the given open subgroup $K$ under the inclusion
of $L$ is a neighborhood of the identity, so $x^N\in K$ for some $N>0$.
For each $i\ge 0$ choose a representative of $x^{N^i}$ in the given
finite set. Two indices $i<j$ have the same representative. Cancelling
the $N^i$th powers gives
$$
x\sim x^{N^{j-i}}.
$$
Since $j-i\ge 1$, the right side is a power of $x^N$ and lies in $K$.

## Assembling the adelic conjugator

For a rational representative with unipotent label, `rationalUnipotentOrbit`
identifies its semisimple part $s$ with the image of a central unit.
It also shows that the same adelic conjugators work for $x$ and
$u=s^{-1}x$. Outside $S\cup V$, both $s$ and $x$ already belong to the
level, so the identity suffices for $u$. On $S$ take the identity as well.

Every place of $V\setminus S$ is finite. Pull the open level back along
the continuous homomorphism `ComponentLocalization.toPlacePoints`.
Apply the local result to the assumed unipotent localization of $u$.
Mapping the conjugacy relation back to the coefficient model gives the
required condition on `localSection u` by `toPlacePoints_onPoints`.
The resulting local choices are the identity outside the finite set $V$,
hence
`exists_atPlace_eq_of_eventually_one` realizes them as a single adelic
point. Restoring the central unit gives `a.pair.Meets S K`.
