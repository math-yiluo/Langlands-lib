# The cochain of an auxiliary embedding and its central restriction

`ZPairCorrectionStatement` isolates the character calculation in Kaletha,
*Covers of reductive groups and functoriality*, §4.5 (arXiv:2209.14357v2, pp. 65 and 67). It uses the
projection of a section in Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §2.2, p. 23. The sign is the one in Remark 4.5.2, where Kaletha
compares the convention of that section with Langlands–Shelstad,
*Descent for transfer factors* (1990), Lemma 3.5.A.

Write $Z_1\to H_1\to H$ for the z-extension. `oldCentreAction` is the action
on $\pi_1(H)$, the character lattice of $Z(\widehat H)$, and `zCentreMap`
is the equivariant projection from $\pi_1(H_1)$. In a matrix realization of
the dual data let $e$ be a continuous Weil section of the endoscopic group
extension, with central factor set $t$ pulled back from the Galois group.
Assume its conjugation agrees on the old dual group with that of the target
section $s$. This is the compatibility used for a pinning-preserving section.
Assume the target dual group is closed and the action on its centre agrees
with the given Galois action. The statement uses `ZProjectionStatement`
and `ZParameterStatement` as hypotheses.

For every z-pair map $\xi$ there is a unique parameter cochain $u_1$ for
the transported label such that
$$\xi(e(w))=\operatorname{new}(u_1(w)^{-1})s(w).$$
Thus $u_1$ is Kaletha's $r_1^{-1}$. The sign comes from the negative
differential in the parameter condition. The quotient by $s(w)$ centralizes
the old dual group and therefore belongs to the new centre, since that
centre and the old group generate the target dual group. Its projection to
$\widehat Z_1$ is the KS parameter, so $u_1$ projects to the inverse.

The last assertion concerns an auxiliary torus with lattice $N$, a lattice
map $f$ to the base torus lattice, a map $l$ to $\pi_1(H_1)$ and a map $i$
from the lattice of $Z_1$. Assume $fi=0$ and $li$ is the canonical inclusion.
On any ordinary cocycle $z=f^*k\cdot l^*u_1/f^*r$, the two factors pulled
back from the base restrict trivially. Provided the ordinary pairing $A$ is
natural along the given map on rational points of $Z_1$, the restriction of
$A(z)$ is the inverse of `ξ.lambdaH P .prime`, equivalently
`ξ.lambdaH P .renormalized`. This computes the sign for the toral expression
in `AuxiliaryTorusStatement`. It assumes the lattice and pairing
compatibilities and does not assert existence of a geometric section or
independence of all choices of embeddings.
