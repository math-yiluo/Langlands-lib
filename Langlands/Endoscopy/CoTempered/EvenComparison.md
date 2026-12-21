# Normalized functors on full and special even orthogonal groups

This module applies the component comparisons to the parabolics in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.2 p. 17, Lemma 7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparisons are derived from the matrix description and the normalized
functors in `ComponentFunctors` and `ComponentChart`.

For any standard flag $s$, write $P=MU$ for `outer s` in
$G=\mathrm O^d_{2m+2}(F)$ and $P^\circ=M^\circ U$ for `inner s` in
$H=\mathrm{SO}^d_{2m+2}(F)$. The intersections forming `inner` agree
with the special orthogonal matrix model via `specialTransport_full`.
Here `restrictLevi` restricts through $M^\circ\to M$.

* `modulus` identifies the Haar characters of conjugation on $U$ at
  every $g\in M^\circ$. The radical lies in $H$, which is open.
  The same inverse square root therefore normalizes both Jacquet modules.
  `jacquet` identifies $r_{P^\circ}(\pi|_H)$ with
  $(r_P\pi)|_{M^\circ}$, keeping each vector representative (`jacquet_mk`).
* If there is no wing or the common cuts already reach $m$, the fixed
  involution lies in $M$. `stableInd` applies the single-coset comparison
  to identify $(i_P\sigma)|_H$ with $i_{P^\circ}(\sigma|_{M^\circ})$.
* Otherwise $P\le H$. `wingInd` supplies an intertwining inclusion $j$
  of that connected induction into the restriction. Its image and its
  translate by the involution give a direct sum exhausting the restriction,
  as expressed by `Tempered.ConjugatePieces`. This covers each of the two
  split terminal flags.

At any positive `FullCut`, `occursTwist_iff` assumes connected rational
`CutData` at the intersection and irreducibility of $\pi$. A supercuspidal
GL twist of real exponent $s$ with the given test on its unitary base
occurs for $\pi$ exactly when it occurs for some irreducible subquotient
of $\pi|_H$. Occurrence uses an irreducible external tensor subquotient
of normalized Jacquet restriction. The residual factor may change.
`occursTwist_iff_constituent` obtains the finite length and admissibility
needed to recover the tensor using the connected chart and index two.
The application uses the canonical local-field data of $F$ on both sides.
