# The selected trace kernels as restricted tensors

Let the rank be $r+1$ with $r>0$, and suppose Mezo's first assumption
holds. `KPTraceCoverData.traceArchLift` views the infinite splitting used
by the trace as a map to the subgroup lying over purely archimedean
matrices. This follows by projecting the splitting and then taking the
finite component.

`SectionKernelPair` is a condition on two smooth compact kernels $j,g$ at
infinity. It asks for local factors matching on all paired split slices,
with the inverse coefficient law on the cover. Their ordinary product must
give $j$ and their covering tensor evaluated on `traceArchLift` must give
$g$. The families are indexed by all places to use `KPSectionInfiniteSlices`.
Only the infinite entries are used in these conditions.

`SectionKernelPair.selected` attaches matched ordinary and anti-genuine
covering Schwartz–Bruhat tests at a nonempty finite set $V$, with tame
places outside $V$. It constructs `KPSectionWordData` and identifies the
two tensors pointwise with the initial kernels `kpLinearRestrictedTest`
(in group scheme coordinates) and `selectedAdelicKernel`.

The proof retains the infinite factors and supplies the standard units
outside $V$. The coefficient law at finite places follows from
`selectedCoverCovariance`, and the cofinite condition follows because $V$
and the set of infinite places are finite. The finite-place match is
`KPLinearOrbitalMatch` transported through the twisted equivalence. On the
ordinary side `kpTraceCompletion.unique` identifies the continuous completion
isomorphisms fixing the number field with the canonical choices. Apply
`kpTraceCompletion.tensor` with every multiplier equal to one. On the cover,
factor each argument as the image of its infinite component times
`traceFinitePart`, and use `KPArchRadial.restrictedTensor_split`. The two
kernel identities transfer continuity and compact support to the tensors.
The existence of the archimedean matching factors is a hypothesis here.
