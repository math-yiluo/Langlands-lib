# The finite local components of the exceptional representation

`kpThetaFiniteComponent` proves the finite-place consequence of Kazhdan
and Patterson, *Metaplectic forms*, Theorem II.2.1, p. 118, formulated in
`KPThetaFiniteComponentStatement`. For the continuation and residue map
in the statement, let \(V_\theta\) be the span of the residues of smooth
Eisenstein sections. At each finite place \(v\), there is a nonzero
equivariant map from \(V_0(\omega_v)=\operatorname{im} I_{w_0}\) into
\(V_\theta\), and the ranges of all such maps span \(V_\theta\). The action
on the residue space is right translation through the local embedding.

The proof applies `kpThetaFiniteComponent_of_kFinite` to
`kpThetaFiniteComponentKFinite`. For \(r\ge 2\), the implication restricts
the given continuation and residue data to the archimedean compact-finite
sections. On these sections, local factorization and nonvanishing give
isotypy. The local image is irreducible and admissible, and the finite
place action commutes with the compact action at infinity. The implication
therefore uses `residue_isotypic_of_archimedeanFinite` to pass to the full
smooth residue span with the same local type. For \(r\le 1\) it obtains
isotypy directly from the small-rank kernel and continuation results and
the local factorization and nonvanishing of the long operator.
