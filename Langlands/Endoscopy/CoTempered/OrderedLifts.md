# The ordered normalization from representatives on Levi factors

`OrderedLiftsStatement` gives a criterion for the action of the chosen
representatives on the full Levi. The intended coordinates are those of
the signed permutations of the general linear blocks in AGIKMS §1.10,
pp. 29–31. A permutation moves the entry to its destination and the sign
there decides whether to apply the automorphism of its block. The residual
factor stays fixed.

The first assertion is an equivalence. The full signed action, together
with involutivity of the automorphisms at the occurring blocks, holds
precisely when the following conditions hold in the ambient group.

* For two Weyl elements the inverse representative of their product times
  the product of their representatives centralizes the embedded Levi.
* For each block permutation preserving classes and each single reflection,
  conjugation on a single general linear factor has the prescribed signed
  action and the representative commutes with the residual factor.

These tests allow representatives to differ from a multiplicative section
by elements centralizing the Levi. They include the empty list of blocks.

The second assertion applies the criterion in the common local field, in
the degree range of `PacketInput`. It assumes the ordered orbital,
rational orbital and matching comparisons. `OrderedLifts.Realization`
specifies the unpaired Arthur operators, the standard general linear
sources, countability, the representative tests, the residual cuts with
the grid and local transfer data, and `OrderedExtension.Normalized` for
each cycle decomposition. The latter includes the original normalization
on full matching tests and the geometric comparisons on the quotients.
These data give `OrderedNormalization.Data` on the same presentation with
the same operators, cuts, countability, automorphisms and standard sources.
This is an internal reduction for the application of AGIKMS Lemma 6.3.1,
pp. 106–107. Existence of the analytic realizations remains an input.
