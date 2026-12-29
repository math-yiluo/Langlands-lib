# Spanning the split part by signed central cocharacters

For \(t\in\mathbb R\), `signedSlice t` is the integer function
\[
   f_t(u)={\bf1}_{t=u}-{\bf1}_{t=-u}.
\]
It is odd. For a real diagonal \(d\) in classical coordinates,
`sliceVector d t` applies this function to the left coordinates.
`exponent_sliceVector` recovers \(f_t(d_i)\) at every matrix position
when the non-linear coordinates obey \(d_{i^\mathrm{rev}}=-d_i\).
An unpaired middle position is fixed by reversal, hence has value zero.

`HasEntry.equal_of_level` uses `HasEntry.weight` to detect an occurring
Lie algebra entry in a weight space. If the two level exponents coincide,
that weight vanishes at the regular element and so is zero. Consequently
the two diagonal entries agree on every diagonal element of the split
part. `RootModel.slice_mem` applies this result to the difference, sum,
doubled and single coroot shapes in `Coroot.positive_iff`. Each positive
Levi coroot annihilates the slice vector. Assuming the slice is fixed
by the Galois action, it is therefore a split central cocharacter.

`RootModel.SplitShape` requires every split element to have a real
diagonal presentation, the opposition above in the non-linear cases,
and Galois invariance of its slices. For a root model satisfying this
condition, `RootModel.spans` proves the real spanning hypothesis of
`ArchimedeanTwistSpan`. Take the finite set of all diagonal values and
their negatives. The sum of the slice differentials with coefficients
\(t/2\) reconstructs each entry \(u\), since the contributions at
\(u\) and \(-u\) add to \(u\). At zero the signed characteristic
function vanishes. This argument needs no choice of independent blocks.
