# Computing the cardinality of one twist class

`Langlands.Ngo.Counting.fixedMass` proves [`FixedMassStatement`](FixedMass.md).
It implements the count for one class in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Proposition 8.2.5, pp. 144–146, with the rational coset correspondence and the map of stabilizers supplied by the hypotheses.

## Representatives and arrow labels

Write \(H\) for the stabilizer of \(x\) in \(G\), \(L=\ker\rho\), and \(S\) for the finite double coset transversal. An element conjugating a twist to \(p\) gives an arrow to an object of twist exactly \(p\). Between two such objects the arrow labels lie in the twisted centralizer of \(p\). The range hypothesis lifts each label to \(H\), and equivariance identifies its effect on the points with left translation on the rational cosets. Conversely, a translation between those cosets gives an arrow labelled by the image of the translating element.

For each \(s\in S\), choose the object \(r_s\) of twist \(p\) whose point maps to \(sK\). The covering condition on \(S\) gives an arrow from every object of the class to some \(r_s\). Disjointness of the double cosets forces \(s=t\) whenever there is an arrow from \(r_s\) to \(r_t\). Thus `ArrowsTo` from \(r_s\) to the family has the cardinality of the endomorphism type of \(r_s\).

## Automorphism orders and volumes

The stabilizer \(B_s=H\cap sKs^{-1}\) contains \(L\) by equivariance. Sending an endomorphism to its label gives a bijection with \(\rho(B_s)\), whose cardinality is \([B_s:L]\) by `Subgroup.relIndex_ker`. The index is positive by [`ActionOrbital.unitMass`](../../Endoscopy/ActionOrbitalProof.md). Since `Nat.card` is zero for infinite types, this proves finiteness of the arrow types.

The first part of [`GroupoidCardinality.presentation`](../../CategoryTheory/GroupoidPresentationProof.md) now supplies finiteness of the groupoid and computes the count. Each representative has weight \(\chi(p)\). The reciprocal index sum in `unitMass` gives the second equality in
\[
  \sum_{s\in S}\frac{\chi(p)}{[B_s:L]}
  = \chi(p)\sum_{s\in S}[B_s:L]^{-1}
  = \chi(p)\operatorname{vol}_{dt}(L)
      \int_{H\backslash G} \mathbf 1_U(g^{-1}x)\,d\nu.
\]
