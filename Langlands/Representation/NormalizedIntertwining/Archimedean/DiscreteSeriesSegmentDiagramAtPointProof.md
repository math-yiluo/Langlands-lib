# The discrete series segment diagram at a point

`discreteSeriesSegmentDiagramAtPoint` proves
`DiscreteSeriesSegmentDiagramAtPointStatement` for both $\mathbb R$ and
$\mathbb C$. This is the point assertion of Mœglin and Waldspurger,
[*Le spectre résiduel de GL(n)*](https://www.numdam.org/articles/10.24033/asens.1595/),
Lemma I.8 (ii), printed pp. 634–638, with the strip hypotheses of
`DiscreteSeriesSegmentInputs`.

Assume the fine and center differences in (a) and (c) have real part
strictly greater than $-1$ at $s$, and the permutation is increasing on
each segment as in (b). Every value of $A_2$ at $s$ and every value of
$A_3$ at $s$ have equal images as sets of functions on $\mathrm{GL}_N(F)$.
The family $A_4$ is holomorphic at $s$, and so is $N_\sigma$ for every
realization $E$ satisfying the stated properties.

## From centered pairs to the diagram

The theorem applies `realLongDiscreteSwapReduction` to the real swap
proved below. The reduction combines the following arguments.

* For a decreasing fine source, the inversion differences for the product
  arrow have nonnegative real part. For the consecutive reversal the
  inversions are internal to the segments. Regular restriction identifies
  the values with the ambient normalized values. The range comparison
  `discreteSeriesCenterStripRange` starts with segments sorted by their
  endpoints and transfers the equality back through adjacent exchanges.
  The center strip ensures that every exchange involves unseparated
  endpoints. The input needed at such exchanges is irreducibility of the
  centered pair.
* To prove irreducibility, `centeredSegmentPairQuotientReduction` uses
  quotients of decreasing fine inductions for both the pair and the pair
  with negatively conjugated centers. Over the reals,
  `centeredSegmentPairSingletonInduction` obtains the quotients by
  deleting and restoring an extremal entry. When that entry has to pass
  the other segment, the induction uses a singleton swap. Over the complex
  field the discrete blocks have rank one, and the character segment swap
  gives the pair comparison used in `complexDiscreteSeriesSegmentDiagramAtPoint`.
* The ordered image inclusion yields local image equality by the fine
  strip regularity and the restricted cocycle. The reversal realization
  identifies the common image with the embedded induction of the segment
  quotients. `discreteSeriesQuotientRegularityViaImages` uses compact charts
  and division by affine denominator factors in the cleared composition
  identity to prove holomorphy on this induction for each realization.
  Composing with the regular reversal gives holomorphy of $A_4$.

## The remaining real swap

The real reduction treats pairs off the discrete-series lattice, pairs of
singletons and pairs of character segments separately. Reflection and
Hermitian transposition reduce the lower endpoint band to the upper one.
`realCharacterSegmentDiscreteSwap` treats a segment of characters and a
rank-two discrete singleton. Thus `RealLongDiscreteSwap` concerns a first
segment of length $k_0+1\ge 2$ on a rank-two discrete block and a second
segment of length one. Here $x_i$ denotes the center parameter of the
centered induction. Put $U_i=\Re x_i+k_i/2$ and let $t_i$ be the discrete
parameter, zero on a character and half the weight on an induced block.
`realLatticeUpperEndpointsBound` gives
\[
 0\le g=U_1-U_0\le |t_0-t_1|
\]
from the lattice condition and $g\in\{0,1/2\}$.

If $t_1\le t_0$, then $U_1+t_1\le U_0+t_0$ and
$U_0-\Re x_1<1+t_0-t_1$. Apply `realDualExteriorIteration` to the first
segment. Each step increases its weight by one and lowers the other
center by $1/2$. This brings the pair into the range of
`realCenteredPairWeightedSwap`. To descend each step,
`realDualExteriorTranslation` supplies a central projection for a shifted
dual exterior power. The upper exponent bound forces the full exterior
degree onto the first segment at the target character. The compact
multiplicity comparison then descends the swap.

If $t_0<t_1$, both parameters are positive and both blocks have rank two.
Apply `realDualExteriorDominant` with $g\le t_1-t_0$. Its induction raises
both weights at fixed centers until the first weight is at least
$\max(2,k_0)$. For simultaneous descent, cancel the upper singleton
exponent from the joint spectrum. The remaining bound forces the first
segment to take its prescribed degree as well. At large weight, reflect
the centers and apply the one-block iteration to the singleton. In degree
at most one the first $k_0$ upper entries of the long segment persist.
After their cancellation the singleton dominates the remaining real
parts. Hermitian transposition of the reflected isomorphism and its
inverse returns the required swap. This proves `realLongDiscreteSwap`
and completes the point assertions in both fields.
