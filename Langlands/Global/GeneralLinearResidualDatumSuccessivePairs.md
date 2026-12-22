# Successive matching unit gaps and repeated half-steps

`HasSuccessiveUnitPairs L s` means that there are two matching unit gaps
$(i,j)$ and $(k,l)$ with $i<j\le k<l$. Matching requires equal labels
at the ends of each gap, and the exponent differences are complex equalities.
`HasRepeatedHalfStep s` means that at four strictly increasing indices
the exponents are $z,z,z-1,z-1$ with $\operatorname{Re}z=1/2$.

For a packet evaluation with $b\ge3$ blocks, `repeated_of_no_successive`
proves that in the absence of successive matching unit gaps, $b$ is even
and `HasRepeatedHalfStep s` holds. Hence `successive_of_regular` gives
successive gaps whenever the labelled exponents are distinct, since
`HasDatumPacketEvaluation.common` gives a common label.

## Proof

By resonance there is a matching unit gap. Take its start $k$ as far
right as possible. If there are no successive gaps, every gap crosses
the cut after $k$. This gives the following three restrictions.

* By `pos_of_no_prefix_wall` and `neg_of_no_suffix_wall`, the real parts
  through $k$ are positive and all later ones negative. Reflection takes
  the prefix bijectively to the suffix. Thus $b=2(k+1)$ in zero-based
  indexing, so some slot precedes $k$.
* The indicator of the prefix is a matched gap profile. Applying
  `matched_bound` with both signs bounds the real part at the start of
  the chosen gap by $1/2$ from above and at its end by $-1/2$ from below.
  The unit difference forces both equalities.
* By `strict_suffix_bound`, at least two matching pairs start at or after
  $k$. Both must start at $k$, so their targets are distinct with the same
  exponent. Reflection of these targets gives two distinct occurrences of
  $s_k$ in the prefix. This supplies the repeated half-step.
