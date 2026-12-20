# Boundary classes represented by modifications

In the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3, pp. 72–73, the boundary from a fibre component group
is compatible with the local sequence. Here is the geometric calculation
on the global side, with the left action convention of
`FppfTorsor.IsModification`.

Use the curve, neutral inclusion `J → K` and finite support of
`NeutralBoundary`. For a tuple `d`, `LabelledReduction` consists of a
`J`-torsor and an equivariant open immersion into the trivial `K`-torsor.
The image in each exceptional fibre is exactly the component with the
specified label. Elsewhere it is the whole fibre.

`exists_labelledReduction` specializes the open model from
`NeutralKernelOpen` at the identity parameter. The specialization of its
map is the composite of the first projection, the original map and the
projection to `K`. Both projections are isomorphisms, so this transports
the open immersion and its image. The computation `tupleBoundary_code`
gives the class of the specialized torsor.

For two pieces `U` and `V` with maps from an overlap `W`, sections with
these labels lift to frames of the reduction. `LabelledReduction.modification`
compares their ratio after the open immersion, which is a monomorphism.
Take `U` avoiding `v` and `V` meeting the exceptional set at most at `v`.
Take the unit on `U` and a section `z` on `V` having label `c` above `v`.
The overlap misses the support, so `z` there has a unique lift `g` to `J`.
The frame on `V` is the translate by `g` of the frame on `U` on the overlap.
Thus `exists_boundary_modification` realizes the boundary of `c` by a
modification with this transition. Uniqueness refers to the transition.
No covering condition or gluing theorem is needed to exhibit this torsor.
The comparison of its class with local coinvariant coordinates is separate.
