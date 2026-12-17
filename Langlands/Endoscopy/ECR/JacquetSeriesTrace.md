# Jacquet restriction on finite-length twisted traces

`SymmetricBlocks.JacquetOperator.onFinite` computes the value of **any**
linear Jacquet operator satisfying the irreducible trace rule on the twisted
distribution of a finite-length admissible smooth representation of
$\mathrm{GL}_{d+m+d}(E)$. The result is the distribution of its actual
normalized Jacquet module with the induced involution, measured in symmetric
product coordinates. The rank $d$ is positive and $m$ can be zero.

This gives the finite-length interpretation of the passage to twisted
characters in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Appendix C.2–C.3. It is derived from the stable series construction and
exactness as follows.

* On an exchanged pair, the difference of the complementary projections
  acts by $+1$ on the first summand and $-1$ on the second. It commutes with
  the group and anticommutes with the twisting operator, even if the ordinary
  summands are isomorphic. By `jacquetTrace_scale` the trace on the Levi is
  equal to its negative and thus vanishes. On a zero space the same argument
  works with the identity.
* `jacquetTrace_series` applies equivariant trace additivity to each stable
  subrepresentation and quotient. The sum that remains contains one term
  `fixedJacquetTrace` per fixed occurrence, with the involution inherited
  at that occurrence. No splitting of the series is used.
* `Series.twisted` gives the corresponding sum before restriction. Linearity
  and the irreducible trace rule identify its image term by term with the
  sum on the Levi. No value of the operator outside the finite character
  span enters this computation.
