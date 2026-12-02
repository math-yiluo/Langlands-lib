# Compactness of preimages in finite locally split covers

Let \(\pi:E\to G\) be a surjective homomorphism with finite kernel and give \(E\) the
topology of an open local splitting (`LocalSplitData`). For locally compact Hausdorff
\(G\), `LocalSplitData.isCompact_preimage` proves that inverse images of compact sets
are compact. Choose a compact identity neighbourhood in \(E\). Openness of \(\pi\)
allows a compact subset of \(G\) to be covered by finitely many translates of the
image of the interior of this neighbourhood. Lifts of the translating elements and
translations by the finite kernel then place the inverse image inside a finite union
of compact sets. Continuity of \(\pi\) makes that inverse image closed.

Pulling back a countable compact cover gives `LocalSplitData.sigmaCompactSpace_of_finite_kernel`.
If a compact subset meets every coset \(Pg\) in \(P\backslash G\), its inverse image
meets every coset in \(\pi^{-1}(P)\backslash E\). Taking the image under the quotient
map proves `LocalSplitData.compactSpace_leftQuotient_comap`.
`doubleCoset_comap_bijective` is an algebraic counterpart. It transports an indexing
of \(P\backslash G/Q\) by inverse representatives to an indexing of
\(\pi^{-1}(P)\backslash E/\pi^{-1}(Q)\) by the inverses of chosen lifts. Surjectivity
allows the left factor to be lifted and the remaining right factor lies in the
preimage of \(Q\).

These are consequences of the continuity, openness and local compactness lemmas for
`LocalSplitData` and of the algebraic coset relations. They supply the compactness
and orbit hypotheses for the geometric lemma in a finite cover.
