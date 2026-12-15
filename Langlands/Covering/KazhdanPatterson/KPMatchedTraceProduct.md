# Product formula for the trace transfer scalar

The scalar in `kpMatchedLiftTrace` depends on the local power map and on the
choice of Haar measures. This module separates these contributions and
computes the product of the arithmetic factors. It derives the calculation
from `kpMatchedTraceScale`, the first Mezo assumption and the number field
product formula.

Suppose $r>1$ and the first Mezo assumption holds. At a nonarchimedean local
field of characteristic zero, the coprimality at rank $r$ forces the center
degree to be one. Thus the character lift constant is $(\sqrt{|n|})^r$.
Dividing $|n|^r$ by this nonzero constant gives the same square root factor,
so `kpMatchedTraceScale_eq` gives $(\sqrt{|n|})^r s$ for Haar ratio $s$.

For a number field $K$, `kpInfinitePowerScale` is
$(\sqrt{n^{[K:\mathbb Q]}})^r$. Let $V$ be a finite set of finite places
whose complement among finite places is tame. Then
`kpMatchedTraceScale_product` proves

$$
  (\sqrt{n^{[K:\mathbb Q]}})^r
  \prod_{v\in V} (\sqrt{|n|_v})^r s_v = \prod_{v\in V} s_v
$$

with the local factors on the left expressed as the trace transfer scalars.
`kpFinitePlace_residueAbs_natCast` identifies the normalized absolute value
in the local character formula with the norm of the diagonal adele's finite
projection. Outside $V$ this norm is one. The multiplicities of the infinite
places sum to the field degree. Taking square roots in the product formula
for $n$, then raising to the power $r$, gives the required cancellation.
