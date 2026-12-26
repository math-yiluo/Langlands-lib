# Comparing the second Langlands–Shelstad factor with the root tuple product

`Langlands.Endoscopy.Cover.comparisonRoots` proves `ComparisonRootsStatement`.
This is the $\Delta_{II}$ calculation in the proof of Kaletha, *Covers of
reductive groups and functoriality*, §4.5, Proposition 4.5.1, p. 66, with
the representatives of §4.1, p. 55. The sign and the character follow
Kaletha, *On L-embeddings and double covers of tori over local fields*,
Remark 3.1.3 and Definition 3.2.1. The character is evaluated with free sign
$+1$ and the product runs over Galois orbits, including both members of
each asymmetric pair.

The proof first works on a Galois lattice. On the complementary set $S$
write $r=\alpha(\gamma)$. In `IsRootTuple.exists_of_datum` take
$$
  y_\alpha=\frac{a_\alpha r}{r-1}.
$$
Regularity makes this a unit. Replacing $\alpha$ by $-\alpha$ sends $r$
to $r^{-1}$ and $a_\alpha$ to $-a_\alpha$, so
$y_{-\alpha}=a_\alpha/(r-1)$. The coordinates have ratio $r$ and
difference $a_\alpha$, and the formula is Galois equivariant. Conversely
`extend_differences` uses the differences on $S$ and keeps the initial
data elsewhere. The differences are nonzero since $r\ne1$.

For tuples $x,y$ over the same point, put $d_\alpha=x_\alpha/y_\alpha$.
Cross multiplication gives $d_{-\alpha}=d_\alpha$, so $d_\alpha$ belongs
to the units of the field fixed by the stabilizer of $\{\alpha,-\alpha\}$.
The ratio of character values at $\alpha$ is $\chi_\alpha(d_\alpha)$.
Negation defines an involution on Galois orbits. Galois equivariance
allows the use of $-\alpha$ as representative of the opposite orbit.
On a two-element orbit of this involution the two ratios are inverse
by the negation rule for $\chi$. At a fixed orbit the quadratic
restriction of $\chi_\alpha$ gives the norm sign. `tupleChi_div` divides
out these signs and applies `Finset.prod_involution`.

When $x_\alpha-x_{-\alpha}=a_\alpha$ throughout $S$, the argument
$(r-1)/a_\alpha$ is $x_{-\alpha}^{-1}$. Its character value is
$\chi_{-\alpha}(x_{-\alpha})$. Reindexing the product by the same
involution proves `deltaII_of_differences`. If the difference condition
holds only on symmetric roots, compare $x$ with $y$ constructed above.
On each symmetric root the equality of differences gives
$(r-1)x_{-\alpha}=(r-1)y_{-\alpha}$, hence equality of the coordinates.
The sign is then trivial since $1$ is a norm, so `tupleChi_eq` gives
the same product. This proves `deltaII_of_symmetric`.

Finally `comparisonRoots` uses the stability of `rootFinset` and
`rootFinsetFrom` under Galois and negation to apply these calculations
to their difference; `isGaloisRootSet_sdiff` shows that the difference
of two such sets is again Galois stable, closed under negation and free
of zero. Rationality of the image point follows from
`isRationalPoint_pointValues`. The last equality uses the data constructed
by `extend_differences` in `deltaII_of_differences`.
