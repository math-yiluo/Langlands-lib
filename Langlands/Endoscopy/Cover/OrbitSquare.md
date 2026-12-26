# The square of the classical χ-cochain ratio on the signed root cover

`OrbitSquareStatement` is an ordinary character calculation for the χ-data
in Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, proof of Proposition 4.5.1, pp. 66–67. That argument uses
the quotient of the two χ-cochains as a parameter for the genuine character
on the difference cover. The statement isolates the consequence obtained by
squaring, in the classical coordinates of `ComparisonMatrices`.

Take the data of `TransferFactor.Weil.IsQuasiSplitTransferData` over a
nonarchimedean local field with separable closure $K$ and an admissible
`IsQuasiSplitChoice` on a torus $T$. Let $S$ be its roots in $G$ outside
the subsystem from $H$. Given splitting of $T$ over $K$ and stability of
$S$ as a Galois root set, form the signed root datum $B$ of $S$. For any
two systems of `ChiCoordinates` for the choice, put
$$
  z(w) = (r_G(w)/r_H(w))^2.
$$
The assertion is that $z$ is an ordinary dual cocycle and, for **every**
tuple $v$ of lifts in $B$ over $t$, the ordinary pairing satisfies
$$
  \langle z,t\rangle = \left(\prod_{O}\chi_{\alpha_O}(v_O)\right)^2,
$$
where $O$ ranges over signed orbits in $S$ and $\alpha_O$ is the
representative used by the cover. The right hand side uses the original
χ-data. The Weil transversals and orbit representatives in the two
classical coordinates may be chosen independently.

The calculation uses the ordinary orbit normalization in
`Toral.IsTorusCorrespondence`, applied to the quotient of the χ-data by
their inverses. The gauge signs disappear on squaring and the common
orbits cancel. This supplies the orbit pairing hypothesis of
`AlignedComparisonStatement`. A lift of the unsquared parameter and the
covered embeddings are separate questions.
