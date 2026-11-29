# Compactly supported trace on an analytic étale Galois cover

Consider a finite-deck analytic étale Galois cover of Hausdorff localized analytic spaces. Each space has a specified field-valued geometric point family with surjective underlying-point projection. For a module sheaf on the base, pullback to the cover is the existing restriction on étale tests. The finite deck trace descends to a natural map from compactly supported sections of this restriction to compactly supported sections on the base.

The image of any compact support bound on the cover is a compact set in the base. Its complement is open. Above that open, the original section vanishes by the local germ criterion and étale separation. The deck maps preserve this inverse image. The restriction of the trace is the finite deck sum, which therefore vanishes over the inverse image. Its images cover the complement, so the image of the original compact bound also bounds the support of the trace.

The underlying map of the finite deck cover is proper. The composite of proper
pullback with `etaleGaloisCompactTrace` acts by the order of the deck group, as
`etaleGaloisCompactRestriction_trace` proves on underlying sections. For the
compact support construction and the degree law, see Berkovich, *Étale
cohomology for non-Archimedean analytic spaces*, §§5.1 and 5.4, Theorem 5.4.1(d),
p. 107. The construction uses the deck sum for this Galois case.
