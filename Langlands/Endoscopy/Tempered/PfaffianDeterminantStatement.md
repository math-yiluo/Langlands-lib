# The determinant in even orthogonal coordinates

`Langlands.Endoscopy.Tempered.PfaffianDeterminantStatement` records the
normalization of the classical squared Pfaffian identity for
`pfaffianSum`. This auxiliary identity allows the Pfaffian coordinate in
`EvenOrthogonal.evenInvariant` to supply the determinant when comparing
regular fibers. The comparison serves the regular coefficient argument
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3,
Appendix D.4, pp. 188–189.

Let $F$ be a field of characteristic zero and $m\geq 0$. Fix a bijection
$e$ from $\operatorname{Option}(\mathrm{Fin}(m))\times\mathrm{Bool}$ to
a finite index set $I$. For any skew-symmetric matrix $A$ on $I$ over
$F$, including a singular one, the sum
$$
 P_e(A)=\sum_{\sigma\in S_I}\operatorname{sgn}(\sigma)
 \prod_j A_{\sigma(e(j,\mathrm{false})),\,\sigma(e(j,\mathrm{true}))}
$$
satisfies
$$
 P_e(A)^2=\big((m+1)!\,2^{m+1}\big)^2\det A.
$$
The multiplicity counts all orders of the $m+1$ pairs and the two
orientations of each pair.
