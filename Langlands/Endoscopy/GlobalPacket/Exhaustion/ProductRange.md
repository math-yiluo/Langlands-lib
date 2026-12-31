# Arithmetic support of two lower factors

`Target.InRange` allows the sum of a finite set of fitting fixed blocks,
mapped into the ambient classification, and a multiset $v$ together
with its dual. Both parts may be empty. The predicate by itself imposes
no degree equation.

`ProductRangeStatement` assumes `BlockCancellationStatement`. It gives
three conclusions.

* For an ambient linear parameter of positive standard degree,
  `InRange` is equivalent to the disjunction of `Source.Admissible`
  and `Source.Proper`.
* Relabelling by a `HeckeRelabel` preserves the range when the new
  embedding agrees with the relabelled one on fixed cuspidal classes.
  The target and the type function are unchanged.
* Given `T.ProductTests U V`, two sums in the ranges for $U,V$ with
  the same embedding and type function add to a sum in the range for
  $T$. If `P.ProductBlocks` reads these two sums at radius $t$ and the
  class of $\psi$, separation and rigidity give $t=P.t(\psi)$ and
  identify the underlying multiset of $\psi$ with their sum.
  Consequently $\psi$ is admissible or proper.

This is an arithmetic step for the comparisons in Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2
and (2.5.1)–(2.5.8). It permits intersections between the two sets of
blocks and paired terms in either factor. Application to a stable
distribution requires support of the factors and compatibility of the
transported tests.
