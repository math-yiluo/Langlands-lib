# Restoring pairs at length one

`InitialRebuildStatement` gives the multiset calculation underlying the reconstruction in Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4, p. 398, used in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.2.2(2), p. 123.

Assume that all lengths above a class occurring at length one are odd. Let $\delta$ be obtained from $\phi$ by removing the losses `initialLoss` for every class occurring at length one. If the multiplicity at one is $m$, restore $\lfloor m/2\rfloor$ pairs of length-one blocks, less one pair when $m$ is positive even and the maximum length is $2y+1>1$. The result is `initialRest` for `initialPositive`, the multiset for the tempered part in the segment calculation.

The only blocks present in this result but absent from $\delta$ are exactly $(b,1)$ for the classes in `initialGaps`, where $m$ is positive even and $y=0$. This identifies which generator values cannot be read off by restriction to the reduced parameter. The statement concerns multisets and does not assert a representation-theoretic reconstruction theorem.
