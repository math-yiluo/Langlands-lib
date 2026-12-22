# Leading blocks for the global comparison

`HeckeProductBlocksStatement` gives the vanishing assertion of Arthur,
*The Endoscopic Classification of Representations*, Proposition 3.5.1,
p. 152, under explicit local and global hypotheses. It isolates the
last step of the proof on pp. 161–163, from the product orbit sums
(3.5.11) to the maximal weight argument.

The expansion \(E\) is a sum of integrated irreducible characters on the
coordinates of compatible families, with nonnegative real coefficients.
Indices can repeat the same representation. `E.Bounded` imposes uniform
finite support of the weighted evaluations for each family bound.

`Localization.Regular` combines the hypotheses of `HeckeProductRows`
with finite closure towards leading orbits and triangularity at every
place of \(S\), in the sense of `HeckeLocal`. In particular, the inputs
from local character theory, trace Paley–Wiener theory, transfer and the
trace formula include the section at bounded Hecke type, matching on
regular rows and factorization of the global characters. `Localizes`
requires that each global index be active in some such localization.
Both \(S\) and the finite set of global data may depend on the index.

`ProductLemmas` lists the statements used for assembly, local and product
isolation, summability and the finite positivity argument. Under these
premises any active index in a regular localization lies in a finite
`OrbitBlock` of active indices for the same \(S\). Each probe in this
block consists of one assembled family with coefficient one.

The relevant ordering at a place compares the exponent norm first,
then the Levi dimension in reverse order. A nonzero local orbit entry
can only lead to a weakly larger weight, and equal weights force
positivity. These comparisons hold at every place. Thus the block
condition in `HeckePositive` uses the coordinatewise order, which
suffices for the maximal weight argument. The finitely many orbit tuples
in the product of local closures have finitely supported **weighted**
rows. A prescribed index of coefficient zero can still be included,
since `HeckeProductRows` also realizes an arbitrary finite list of
unweighted entries.

It follows that `Localizes` gives `E.Isolates`. If the sum over all
coordinates of `E.piece` vanishes on every compatible family, every
coefficient in \(E\) is zero. The block conclusion is available
independently of the vanishing identity.
