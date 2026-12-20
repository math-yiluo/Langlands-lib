# The ramified part of the constant root product

The four cases in Mœglin–Waldspurger I.2.2, pp. 32–33, together with
Waldspurger's errata §2, give the [constant arguments](RootResidue.md).
The following calculation applies to the explicit root part of the
comparison in Waldspurger §5.4, pp. 154–155.

`DiagramTransferRoots.ramifiedProduct` multiplies the character values
of those arguments over the orbits where the character is nontrivial on
units. `leading_mul_correction` identifies this product with the leading
constant times the type three correction when the semisimple torus point
and twist period have order prime to the odd residue characteristic,
the norm of that characteristic is less than one, and the two sets of
denominators are units on the unramified orbits. Indeed the differential
scale divides the twist period, and the unramified factors drop out.

For the ramified indices `RamifiedData` requires the following properties.

* Inertia carries the restricted root to its negative.
* The [root field involution](DiagramRootInertia.md) negates the ambient
  denominator and, for active roots, the Lie denominator.
* The character composed with this involution is its inverse.

`ramifiedProduct_sq` computes the square under these hypotheses. Inertia
symmetry forces the semisimple norm value to equal $1$ or $-1$. At these
two values the involution acts on the constant argument $x$ by a sign
$s$. The sign is negative precisely for ordinary or doubled roots at
$-1$. For the other cases the argument is fixed, in particular because
the differential scale is an integer. Thus $\chi(s)\chi(x)=\chi(x)^{-1}$.
Since $x$ is nonzero and $s^2=1$, one obtains $\chi(x)^2=\chi(s)$.
Multiplication gives the square formula and `ramifiedProduct_fourth`
shows that the fourth power is one. The torus pairing in the full
comparison remains separate from this calculation.
