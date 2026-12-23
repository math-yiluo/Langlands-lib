# Twisted Jordan coordinates with two subgroup inclusions

The descent in Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §4.4, pp. 144–146, starts with a point
$\delta=\exp(Y)\eta$. To compare different surviving components one
needs the same calculation after changing the twisted coordinates.

[`TwistChart`](CoverJordan.md) identifies the group of rational points and its twisted
space with the group and space of the regular presentation. The
identification respects both actions and carries the compact subgroup
onto the given one. The origin need only map into the target coset.
Multiplying by the corresponding compact element then identifies the
two cosets, hence their characteristic functions. Conjugation also
commutes with this identification.

`JordanPointWithInclusions` places a representative of the surviving family in these
coordinates. Its hypotheses include the twisted Jordan factorization,
the subgroup logarithm, Levi coordinates for the class chart, and two
inclusions for the subgroup $N_y$ in the component count. The image of
the smaller Levi lies in $N_y$, which in turn lies in the image of the
ambient neutral centralizer. This allows the proper Levi of §5.4,
pp. 153–154, (3)–(5). `range_of_eq` gives the two inclusions when the
first inclusion is an equality. No equality of discriminants is assumed.

* The prime-to-residue-characteristic point lies in the twisted unit
  coset because its Levi coordinate is integral. Under
  `HasExponentialDecomposition`, `compare` therefore gives the support
  theorem and the stabilizer criterion in the connected centralizer
  $D=G_\eta$. `support` and `test` transport the support inclusion in
  $D(F)K$ and the lattice indicator at $t^{-1}Y$ to the presentation.
  The lattice is that of the specified reductive intersection model.
* `moved` intersects the full stabilizer with $N_y$. In one direction
  the upper inclusion gives a preimage in $D(F)$ to which the
  stabilizer criterion applies. In the other direction
  `LeviCoordinates.le` places the full Lie stabilizer in the smaller
  Levi and the lower inclusion puts its image into $N_y$.
  This yields equality with the image of the Lie
  stabilizer, including the subgroup used for quotient integration.
* `action` is the differential of the automorphism of $G$ obtained by
  following the action of $\eta$ by inner conjugation by the unipotent
  part. The twisted action law identifies this automorphism on points
  with $\operatorname{Ad}(\delta)$. `twistedLogDiscriminant` then gives
  equality of the two discriminant factors.

The construction assumes the coordinate identifications. It neither
chooses the original orbit measures nor evaluates the transfer factor.
