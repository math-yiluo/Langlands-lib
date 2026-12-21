# Linear cuspidal tests and the split average

`kpLinearLogScalar K r t` puts the common positive scalar of log idele norm
$t$ into the adelic group of rank $r+1$. The construction uses the infinite
place equivalence and the embedding with all finite components equal to one.
It gives the linear analogue of the split centre calculation in
`KPTraceSplitAverageTest`.

The image belongs to the canonical split subgroup by the description of that
subgroup in general linear coordinates. Centrality therefore makes its
right action trivial on the whole automorphic $L^2$ space. The intertwining
embedding of the infinite factor of a cuspidal class carries this identity
back to that factor. The split averaging formula for integrated kernels
then gives `kpLinearInfiniteOperator_eq_of_splitAverage_eq`.

For `kpLinearRestrictedAction_eq_of_splitAverage_eq`, the proof works
directly with the adelic Haar integral of a test times an orbit vector.
The integrand is continuous with compact support. Use the log determinant
norm at infinity divided by $r+1$ as a height. Left translation by the
scalar adds $t$ to this height. `kpIntegral_height_slab` integrates first
along these translates and then over heights in $[0,1]$. Both the finite
part of the restricted test and the orbit vector are constant along the
inner integral. Its dependence on the kernel is exactly through
`kpArchSplitAverage`. Equal averages give identical operators and thus
identical normalized word traces for all real labels and words, including
the empty word. No compatibility between a label and the height is needed.
