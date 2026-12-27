# Simultaneous trace matching on a level

Fix a test space `A`, a chart origin, a left invariant measure on the group with its Borel structure, and a character $\omega$. A `SliceLevel` for a finite compact type bound $\Omega$ is a finite collection of `SliceBlock`s with the following properties.

* Each block selects compact types in $\Omega$. None of its selected types occurs in the ordinary compact representation at any slice point of a different block in the collection.
* `HasMatrixType` holds for every selected character in each block.
* For $x\in D_r$ and $s\in R$, a continuous linear equivalence $U$ from the representation space at $x$ to that at $s+x$ satisfies
  $$
  U\widetilde\pi_{r,x}(\gamma)
  =c(s)\widetilde\pi_{r+d(s),s+x}(\gamma)U
  $$
  for every twisted point $\gamma$. The group, domains, shifts and phase are those of the block.
* For each test, the trace values on each slice separately extend to a function in the prescribed space of that block.

`SliceMatchingStatement` asserts that for every input test there is one test with left types in $\Omega$ giving the same value on the entire linear span of the slice traces of all blocks in the collection. In particular, let $E_n$ be a compact type exhaustion and take a `SliceLevel` for each $E_n$. If every imaginary evaluation of a transform in the second Levi bases belongs to the span for its assigned level, the transform satisfies `MatchesLevels` of `LeviInterpolation`.

This is a sufficient condition for the matching step in Mœglin–Waldspurger, vol. 1, IV.3.4 (2). It combines the transport and extension arguments of Delorme–Mezo, *A twisted invariant Paley–Wiener theorem*, §8, with the separation of different inducing indices by minimal compact types in the argument following (7.11), p. 366. The separation condition concerns only different blocks at the same level. An application must still supply the blocks, the analytic extension and matrix realization properties, and the span relations with the imaginary evaluations.
