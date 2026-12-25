# Realizing the twisting action by left multiplication

`Langlands.Ngo.Counting.springerCosets` proves `SpringerCosetsStatement`,
the embedding of the geometric affine Springer fibre into integral cosets
used in the proof of Lemma 8.2.6 of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, p. 144.

The change of disc follows the section argument in
`Langlands.Ngo.Local.PicardPointsTwistsProof`. A section after change of
base along an isomorphism comes from a section before the change, by
composing with the inverse on the base. Comparing the pullback projections
shows that corresponding sections give the same generic point. Thus
`integralPoints_baseChangeModel_iso` identifies the two integral images,
also for a noncommutative group.

By `rationalLoopEquiv_mem_integral_iff` the rational loop equivalence
preserves and reflects membership in these subgroups. Applying this to
$g^{-1}h$ identifies the two left coset relations. The induced equivalence
of quotients composed with `fieldCosetComparison` over the algebraically
closed field gives the required bijection $e$. Composing the subtype
inclusion of the affine Springer fibre with its inverse is injective.

The generic compatibility square for the reference map gives
`rationalLoopEquiv_map`, by moving across the two generic fibre
isomorphisms and applying naturality on points. The private lemmas
`sectionsEquiv_comp` and `referenceLoop_comp` check on the first pullback
projection that the reference loop map is composition with the reference
homomorphism.
Finally choose $g$ representing $D(z)$. The formula `functorAction_coset`
computes the twist on the framed class of its loop. By the two naturality
identities the resulting loop is the loop of $f(a)g$. Applying injectivity
of $e$ proves the action formula in the rational quotient.
