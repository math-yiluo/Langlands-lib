# Restricted comparison with a common outside square

`LateCutInputStatement` gives a sufficient condition for the restricted
comparison used in Arthur, *The Endoscopic Classification of
Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, (8.4.1)–(8.4.10). The simultaneous span
and the choice of a square by polarization are internal ways of passing
from the individual stable evaluations to a single discrete realization.

## Data and tests

Fix a positive-degree key, a simple-lift assembly with globalization
$\Gamma$, pair signs $h$, an ordinary `HeckeSetup` $M$ and local transfers
$E$. `CutTests` assumes `OddPairs`, the auxiliary rows, `TrivialEndpoint`,
the two point character relations at the distinguished and auxiliary
places, and `OrbitalMatch` at the distinguished Arthur element. It also
requires local component choices to exist, the embedded local points to
have trivial outside coordinate, and an `OutsideSpace` $S$ with admissible
product tests for these coordinates.

The first conclusion supplies `E.row.ECR2` and existence of an
`OrdinaryAverage` $O$ for this setup and signs. For any such $O$, the
following two implications hold.

* `Generates` implies `Selected` for some root $u$ and vector $w$.
* For any such selection, $w(0)$ is strictly positive if the
  distinguished packet has an occurrence, and `Realized` holds for
  the very same $O,u$.

To describe `Generates`, choose values $Y(f,t)$ of `TransferProduct`
at scale one for **all** variable tests $f,t$. Here $f$ is supported
on the identity component and $t$ is the tuple of auxiliary tests.
`pairs O Y` is the submodule of pairs $(s,w)$ of an outside test and a
vector on the global component group satisfying

$$
 \left(f\otimes t\otimes s,\quad
    z\longmapsto w(s_\psi+z)\,Y(f,t)(z)\right)
 \in \operatorname{cutSpan}(M,h,O.C')
$$

simultaneously for every $f,t$. The first entry uses `outsideTest` in
the coordinates of $M$. The right side is the joint span from
[LateCutComparison](LateCutComparison.md), so each finite combination
uses the same coefficients on source tests and transferred values.

`Generates` requires such a $Y$ and a linear functional $\Lambda$ on
$S$'s tests. The outside tests admitting a vector as above with
$w(0)=\Lambda(s)$ must span a space containing all mixed products
$a^\ast \star b$ of roots. If the packet has an occurrence, $\Lambda$ must be
nonzero somewhere on their span. No other coordinate requires a
prescribed functional. `Selected` requires a pair $(u^\ast \star u,w)$ for some
such $Y$, with $w(0)\ne0$ when there is an occurrence. Its use in the
second implication is independent of how that pair was obtained.

## Stage and specialization

`Realized` asserts existence of packet factors, the matching at the
origin and the packet identity for the class trace, with `PlaceData`
and `Expansion` for the resulting `stage`. This constructor keeps the
field, places, local group identifications, discrete spectrum, transfer,
radius and class of the embedded blocks of $\Gamma$. It uses the trace
of $O$ and the tensor from `withRoot` for $u$.

`LocalSystem.CutPrior` supplies the data for each `GlobalCase` at the
given index, with `Generates` for every ordinary average. The final
conclusion is `L.row.EarlierInput` in the conventions of
[LocalIndex](LocalIndex.md). One fibre satisfies both `Discrete` and
`Earlier`. The point-to-row adjustment accounts for the split
orthogonal endpoint, including a degree-zero factor in a transfer.

This is a conditional reduction. In particular it assumes the
globalizations, earlier Hecke and local inputs, the local transfer
products, the indicated span coverage and detection. Inequalities on
tuples of squares alone do not supply the required equalities on all
variable tests.
