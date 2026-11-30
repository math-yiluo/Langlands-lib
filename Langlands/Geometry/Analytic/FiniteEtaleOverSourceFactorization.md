# The affinoid factorization in finite étale source descent

Let `q` be finite étale from an open set `E` onto an open Hausdorff set `V`.
Suppose the composite `f ∘ q` is finite étale from `E` to an open set `T`.
If the localized restriction of `q` to `E` is étale and
`EtaleHomSheafStatement` holds, then `finiteEtaleOver_of_source_factorization`
proves that `f` is finite étale from `V` to `T`. The field can carry the
trivial norm, and the field and space universes are independent.

For each recognized target chart `W` in `T`, the composite supplies the
recognized chart `P` with locus `E ∩ (f ∘ q)⁻¹(W)`. The middle domain `H`
is the intersection of the open domain `V` and the analytic preimage of
`W`, with its induced atlas. The source chart lifts to `E` and to `H`.
Since `P` is the full preimage of `H` in `E`, the two lifts give a
pullback square. The lift of a test cone through `P` follows from the
chart's factorization property, and the domain and chart inclusions
are monomorphisms. Étale base change makes `P → H` étale, and
the equality `q(E) = V` makes it surjective. The factorization `P → H → W`
recovers the bounded finite étale chart map of the composite, by cancellation
of the chart inclusion of `W`.

`SmallAffinoidSpectrum.finiteEtaleAffinoidModelOfEtaleFactorization` supplies
an isomorphism between `H` and the quotient affinoid spectrum. The reverse
recognition criterion and full recognition idempotence turn that
isomorphism into a recognized subset of the middle saturated atlas.
`IsFiniteEtaleOver.of_comp_of_recognizedImages` then supplies the finite
étale bounded maps on these charts.
