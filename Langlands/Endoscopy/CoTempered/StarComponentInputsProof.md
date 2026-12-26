# Component temperedness after restricting occurrences

`starComponentInputs` proves `StarComponentInputsStatement` with the same universe
parameters. The statement is a degree restriction step for the scalar induction of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Corollary 6.5.2 and §7: when `G.degree ≤ N`, both `PacketInput G`
and `ComponentTemperedInput G` pass from a local system `L` to `StarBounded.cut N L`,
which keeps only the packet occurrences at keys of degree at most `N`.

## The packet hypothesis

The first conjunct is the first conjunct of `starBoundedInputs`
(`Langlands.Endoscopy.CoTempered.StarBoundedInputsProof`), applied to `L`, `G`, `N`
and the bound `G.degree ≤ N`. The packet hypothesis of the component formulation is
the same `LocalSystem.PacketInput`, so nothing further is needed.

## The component tempered hypothesis

Let `H` have `H.degree ≤ G.degree` and let `φ` be a tempered parameter of `H`. The
hypothesis on `L` gives the character identities `L.Character H φ` and the condition
`ComponentTemperedSubset` at the key `H.key φ` of the table of `L`. The bound
`H.degree ≤ N` follows by transitivity.

- The character identities pass to the restricted system by `StarBounded.character`
  of `StarBoundedInputsProof`, which reindexes the packet sums along the occurrences
  of degree at most `N` and keeps both ordered endoscopic factors in range.
- For `ComponentTemperedSubset` the private lemma `StarBounded.component` treats the
  four parts separately. An occurrence of the restricted table `StarBounded.table B N`
  is an original occurrence together with a proof of the degree bound, with the same
  label and pairing. So every member of the restricted support is the label of an
  original occurrence, and component temperedness transfers. Injectivity of the map
  from restricted occurrences to the restricted support follows from injectivity of
  the original map by subtype extensionality. Surjectivity holds because membership
  in the restricted support is witnessed by a restricted occurrence. Finally, the
  original character on the support is pulled back to the restricted support by
  forgetting the bound on the witnessing occurrence; it agrees with the pairing at
  every restricted occurrence because the original one does.

The degree hypothesis of `StarBounded.component` is not used in its proof: on the
restricted table every occurrence already carries the bound.
