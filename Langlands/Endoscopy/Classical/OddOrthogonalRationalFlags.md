# Odd special orthogonal flags and diagonal cocharacters

For a self-dual label $a$ on the antidiagonal basis, `labelWeight` puts
$-a_i$ on each left hyperbolic vector. `label_embedding` identifies the
resulting cocharacter under the [odd orthogonal embedding](OddOrthogonalRationalPoints.md)
with the general linear cocharacter of exponents $-a$.

The calculation works on every test scheme. `torus_matrix` obtains the
matrix of the torus from the determinant-corrected even inclusion. Each
pair has reciprocal entries, so the determinant on the hyperbolic part
is one. The extra axis therefore has torus weight zero. Under reindexing
the two members of a pair have opposite labels and the axis has label
zero by self-duality. Finally, the scale used for the odd lattice is
diagonal. It stays diagonal after pullback because restriction of matrix
points acts entrywise. Conjugation by it fixes the diagonal cocharacter.

For a set of isotropic dimensions $c$, `flagHom` uses the label
`cutLabel .oddSO c`. Over a finite extension of $\mathbb Q_p$,
`flag_membership` identifies the rational points of the dynamic
parabolic, centralizer and unipotent subgroup with the three matrix
subgroups of `standardParabolic` under `realization`. The proof pulls
the dynamic subgroups back along the closed embedding and applies
[the diagonal membership criterion](SymplecticRationalFlags.md) to
the monotone label. `mem_flag_iff` then identifies the parabolic
with the stabilizer of every initial subspace of dimension in $c$.

`flag_eval` evaluates the cocharacter at $t$ by the diagonal formula.
For $c=\{i+1\}$, `singleLevi_eval` applies the [single-cut block
calculation](SplitBCSingleCut.md) to obtain $(tI_{i+1},1)$ in the
Levi coordinates, including $i+1=n$.

The group, positive system and parabolic conventions are those of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§1.1–1.2 pp. 16–17, Appendix A.3 pp. 140–141 and Appendix C.1
pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The calculations derive the scheme and point comparisons from these
conventions and the Library's split matrix and dynamic subgroup results.
