# Infinitesimal slices in the discrete recursion

Arthur, *A stable trace formula III*, §4, pp. 44–45, groups the discrete
terms according to infinitesimal character. The proof of Lemma 4.1 invokes
the inductive definitions of the endoscopic and quasisplit distributions.
This module carries out the grouping in the recursion of *A stable trace
formula I*, §7, pp. 100–101, (7.11), for given parameter maps.

`Diagram.Parameters` assigns each site a space of parameters and maps the
canonical infinitesimal characters of its components into that space. On a
proper link `push` sends the auxiliary parameter to the corresponding
source parameter. It need not be injective. Given a further map `p` of
source parameters into a set of labels, the contribution to a label `ω`
at the next site is determined by the composite of `p` with `push`.
This allows different sequences of transfers to the same site.

`traceSlice` is the linear form `AdelicDiscrete.ordinarySlice` for the
resulting labels. `residualSlice` uses well-founded recursion on the same
rank as `Diagram.residual`. It subtracts `properSlice`, the sum of the
auxiliary slices on the chosen transfer representatives at their shifted
radii. `endoscopicSlice` adds back the residual in the quasisplit case,
where it consequently equals `traceSlice`.

The pointwise sum in `hasSum_residualSlice` is proved by induction on
rank, with arbitrary `p` and radius. Sum the ordinary slices, subtract
the sum of the proper slices, and apply `combine_hasSum` to the induction
hypothesis on each nonzero transfer. The same finite support argument
proves `hasSum_properSlice`. Splitting according to quasisplitness then
proves `hasSum_endoscopicSlice`.

`SliceNull` requires that each grouped auxiliary subtraction kill the
kernel used for transfer. Under this hypothesis `slice_match` evaluates it
on any matching tensor. If the condition holds for every label,
`lowerNull_of_slices` sums the zero values on each kernel and applies
uniqueness to recover `Diagram.LowerNull`.

The summation identities hold for arbitrary parameter maps. They do not
identify these maps with the archimedean transfer of I, §7, establish a
radius formula for that transfer, or prove stability. In particular the
fixed-representative formulas alone do not justify changing representatives
inside a slice.
