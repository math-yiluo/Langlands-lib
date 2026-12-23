# Single-group transfer for a signed cycle

`OrderedSingleStatement` isolates the last one-group character calculation
in the reduction of a signed GL cycle. Its source is the proof of Lemma
6.3.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets* (arXiv:2410.13504v3, §6.3, pp. 106–107).
The formulation in terms of `LeviCycles.single` and `HasSingleTransfer` is
a derived interface for the ordered cycle calculation.

Let the parameter presented by the Levi have standard degree at most that
of the ambient index $G$. Assume `PacketInput G` in the local system and
that the standard-module twists descend to the chosen GL operators. Fix
one GL position and a total flip $\varepsilon\in\mathbb Z/2$.
For every test $f$ on this block with single-factor trace $z$, the first
conclusion produces a test $h$ in the prescribed matching relation $M$
with $S(h)=z$, under one of the following identifications in `Chart`.

* When $\varepsilon=0$, identify the group, Haar measure and representation
  with those of the ordinary target. The target is its character and the
  transported test is assumed to match.
* When $\varepsilon\ne0$, identify the group and Haar measure with those of
  the GL side for a key $y$ satisfying `PairedExtension.BlockImage`. The
  representation may differ by a locally constant character. Require
  compatibility of the group automorphisms and of the operators on the
  images of the standard projection. The target is the stable packet
  distribution in the given test coordinates. Assume existence of principal
  matches for all GL tests and compatibility of these matches with $M$
  after weighting the transported test by the character. The degree of $y$
  equals the GL block dimension, which is strictly below the ambient degree.
  Thus the smaller-degree ECR1 of the packet input applies here.

For the second conclusion, `Geometry` describes the cyclic shift and final
wrap in product coordinates, product Haar measure, the centralizer measures
and their transport, closed orbit embeddings, and the equality of weights.
It uses `Chart` with $M$ given by equality of the weighted twisted orbital
sums at the ordered product with the corresponding target sums. Under these
hypotheses the conclusion is `Tempered.HasSingleTransfer` for that cycle
with the descended wrap and the same $S$. The assertion leaves the
construction of the geometric identifications and matching tests as inputs.
