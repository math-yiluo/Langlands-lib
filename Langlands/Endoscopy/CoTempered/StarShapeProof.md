# The norm diagonal and conjugacy of the associated parameter

`starShape` proves `StarShapeStatement` under `DirectSumLStatement`.
For a good-parity realization and a packet presentation, it expresses
`associatedArtinRep` of the inducing parameter as a sum of Weil twists.
The chosen L-representations $\rho_b$ are trivial on the Deligne group
and their Weil traces agree occurrence by occurrence with those of the
first factors of the blocks.

The proof first compares the traces of the two representatives of the
inducing class given by `StarKeyData.inducingParam` and
`PacketTable.Presents`. Cyclic invariance
removes the conjugation between them. Transport the Weil variable by the
field identification and evaluate the Arthur variable on the diagonal
of the Artin norm. Since the bad part vanishes, the packet trace is a sum
over the good occurrences alone.

For each occurrence, `blockTrace` computes the trace in the tensor basis.
Triviality of the Deligne action on the first factor leaves its Weil
trace, which is the trace of the chosen representative for the label.
For Arthur length $n$ the diagonal entries on the second factor are
$|\cdot|^{(n-1-2i)/2}$ for $0\le i<n$, by `arthurEntry_diagonal`.
Thus a block labelled $b$ contributes
\[
  \sum_{i=0}^{n-1} \nu(w)^{(n-1-2i)/2}\,
               \operatorname{tr}\rho_b(w,1)
\]
at every $(w,d)$, where $\nu$ is the Artin norm. The multiset `weights`
records each label and doubled exponent once per occurrence and index,
including repetitions.

`shapeOfTrace` enumerates the weights and applies `DirectSumLStatement`
to the corresponding twists of the chosen L-representations. The
lemma `weightSize` counts $n$ copies of $\dim \rho_b$ for each $(b,n)$.
Together with `X.degree` this gives the required bijection of coordinates. The
trace of the reindexed sum is the sum of the traces of the twisted
blocks, so the two characters agree on the full product of the Weil
and Deligne groups.

`completeReducibility` gives semisimplicity of the two representations.
The characteristic-zero character comparison `equiv_of_character_eq`
yields a linear equivalence intertwining them.
Writing that equivalence as an invertible matrix gives the simultaneous
change of basis in `InitialFamilyShape`. To put the sum in the required
matrix form `blockFamily`, the lemma `blocks` inserts a singleton factor
in each block. The degree-zero symmetric power acts by one on this factor.
By `weightStrings`, attaching Deligne length one to every entry of
`weights X.φ₀` gives precisely `initialStrings X.φ₀`.
