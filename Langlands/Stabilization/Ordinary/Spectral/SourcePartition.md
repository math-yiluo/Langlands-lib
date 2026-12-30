# Separating parabolic components at one free height

Arthur, *A stable trace formula III*, §5, pp. 71–73, uses the support
conditions (sa) and (sb) in the proof of Corollary 5.2. He restricts
the transforms to components, preserving cuspidality and, in the
endoscopic basis, instability. The following argument handles restrictions
expressed by support on a collection of components at a fixed free height.
The characterization of a given geometric restriction in these terms is
additional input.

For a family \(\varphi_i(y)\) of distributions on the ordinary source,
`offComponents` collects those indexed outside a set \(s\). Write
\(A(s)\) for `sourceWindow`, the space of compact source tests at the
given height annihilated by the full rows of these distributions.
`mem_sourceWindow` unpacks this condition. The spaces are monotone
in \(s\), and intersection of index sets gives intersection of spaces.

For a set \(P\) of parabolic indices, `SourcePartition` requires that
only finitely many indices in \(s\cap P\) have a nonzero row on each
test in \(A(s)\). At each such allowed parabolic index \(i\), it also
requires the ability to match all values of the transform there by a
test in \(A(\{i\})\). `SourcePaleyWiener.localize` proves the latter
for a given index and test from the single-component image description,
the forward algebra and invariance conditions on that transform, and
compatibility with exponential twists. The free height support gives the
required twist eigenvalue, so `SourcePaleyWiener.free_image` applies.

`SourcePartition.split` proves
\[
  A(s)= A(s\setminus P)+\sum_{i\in s\cap P} A(\{i\}).
\]
Subtract one matching test for each active parabolic index. On that
component the corresponding term cancels the original transform and all
other terms vanish. Outside \(s\) every term vanishes. This places the
remainder in \(A(s\setminus P)\), including anything killed by all
rows. The reverse inclusion is monotonicity. If this remainder space
is contained in the local restriction \(K\) and the singleton spaces
belong to the specified parabolic family, `SourcePartition.cover` gives
`ComponentCover` for \(A(s)\).
