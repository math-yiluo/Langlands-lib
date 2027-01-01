# Stabilizer reciprocity from ordinary torus evaluations

Write $G=\operatorname{Gal}(K/F)$ and $W_H=q^{-1}(H)$ for $H\le G$.
`IsStabilizerAbelianization` requires the restriction
$r_H=\operatorname{art}(W_H,-)|_{W_H}$ to be a continuous homomorphism
onto the $H$-fixed units of $K$, with kernel the closure of the commutator
subgroup of $W_H$. The condition concerns each subgroup separately. It is
the fixed-field form of `TorusLLC.IsWeilReciprocity`.

`StabilizerRelationsStatement` takes a nontrivially normed locally compact
field $F$ and a finite Galois normed extension $K/F$. It assumes separation
of $K^\times$ by continuous complex characters, a continuous surjection $q$
from a topological group $W$, the abelianization condition, a natural ordinary
correspondence and the cocharacter formula `IsOrbitNormalized`.
It asserts `IsStabilizerNorm` for **all** inclusions of subgroups of $G$,
and `IsArtinFamily` on every signed datum over $K$. In particular, if $v$
interchanges an index and its negative, the unit $r_H(v^2)$, for $H$ the
index stabilizer, is fixed by the pair stabilizer and is outside the quadratic
norm subgroup. This statement includes characteristic two.

The reduction uses the regular permutation lattice of the Weil restriction
from $K$. In the basis indexed by $G$, the sum $y_H=\sum_{h\in H}e_h$ is
$H$-fixed. Its orbit evaluation has identity coordinate $r_H(v)$. For
$H\le J$, testing $y_J$ on $W_H$ produces the norm product, while testing
it on $W_J$ gives $r_J(v)$. Conjugation moves the basis by translation.
In the index-two case $y_J=y_H+q(v)^{-1}y_H$ for an exchanging $v$, so the
cocycle law compares $v$ and $v^2$. The kernel condition detects the
nontrivial coset of $W_H$ in $W_J$. These comparisons explain the origin
of this implication. This file gives the statement only.

The index and pair stabilizers, induction calculation and restriction of
reciprocity occur in T. Kaletha, *On L-embeddings and double covers of tori
over local fields*, Amer. J. Math. 148 (2026), §2 p. 1235, Lemma 3.4.4
pp. 1244–1245, Lemma 5.3.2 and Corollaries 5.3.3–4 pp. 1263–1265,
source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The reduction to the regular lattice and the quantification over all subgroup
inclusions are derived here. Inverting both the reciprocity and correspondence
conventions preserves the formulas.
