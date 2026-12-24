# A simple coordinate at infinity

`SimpleInfinityStatement` gives a sufficient condition for lifting at a
simple coordinate on a **joint** archimedean block. Arthur, *The
endoscopic classification of representations*, §2.1, p. 61, uses
Paley–Wiener spaces on bounded self-dual parameters for the archimedean
case of Proposition 2.1.1. Corollary 2.1.2, pp. 61–62, gives the simple
projection onto the outer invariants. For a unitary embedding the
corresponding projection is Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv v5, §3.1,
Proposition 3.1.1(b), (3.1.9), p. 44. The statement here isolates the
spectral extension argument under explicit chart and transform hypotheses.

## Parameters and normalization

Let \(I\) index source inducing data and \(J\) the data for the chosen
stable coordinate. For \(a\in J\), use the twisting variables and size of
the ambient chart \(\iota(a)\in I\). Each variable may include directions
from all infinite places at once. In `SimpleSpectrum.Charts`, the two
equivalence relations record parameter identifications, including the
outer action on the stable side where appropriate. We require the union
of source charts over \(\iota(J)\) to be saturated and source equivalence
of two points from the target to imply target equivalence. The map on
indices can have repetitions.

The estimate `Full` uses Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, IV.1.3, (1), pp. 429–432. For each \(N\)
there is one bound over every chart \(i\) and every complex twist \(z\)
on
\[
 (1+d(i)+\|z\|)^N e^{-r\|\Re z\|}\,|f_i(z)|.
\]
Each slice is entire. `Supported` restricts the discrete indices to a
finite set. The first conclusion extends such a target family to an
invariant source family at the same radius, zero off the indicated union,
still supported on finitely many discrete indices.

## Application to orbital rows

`SimpleSpectrum.Model` places transferred and stable tests in a common
space \(S\), with an injective stable transform `read`. In the chosen
normalization the stable transform of a transfer at \(a\) equals the
source transform at \(\iota(a)\), with no scalar multiplier. The stable
tests have invariant transforms with the stated estimates and finite
support. The source Paley–Wiener hypothesis realizes every invariant
family with these bounds and finite support. A common linear evaluation
on \(S\) gives both orbital maps, so the conclusion `OrbitalPair.Lifts`
also applies to restrictions of the regular indices and common measure
changes.

The construction of the actual charts, the Paley–Wiener image, stable
separation and the normalized spectral identity are inputs. No
decomposition of a joint smooth test into a finite sum of pure tensors
is required.
