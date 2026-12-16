# Weighted sums of character traces

`Langlands.FiniteCharacter.CharacterTraceSumStatement` collects the two
character calculations for a finite family of representations. Let $K$
be a field of characteristic zero, $G$ a finite group and $\chi:G\to K^\times$
a character. For each index $i$ in a finite set let $V_i$ be a finite-dimensional
$K$-space with representation $\rho_i$, weight $c_i\in K$ and linear
automorphism $F_i$. One group automorphism $\sigma$ satisfies
$F_i\rho_i(g)=\rho_i(\sigma g)F_i$ for every $i,g$.

For a natural number $n$, `twistedTraceSum` is

$$
 T_n(g)=\sum_i c_i\,\operatorname{tr}\bigl(\rho_i(g^{-1}) F_i^n\bigr).
$$

* If $\chi\circ\sigma=\chi$, write $U_i$ for the simultaneous
  $\chi$-eigenspace in $V_i$. The restrictions `restrict` give a single
  family of automorphisms for all powers. Their `powerTraceSum` satisfies
  $$
   \sum_i c_i\,\operatorname{tr}\bigl((F_i|_{U_i})^n\bigr)
   =\frac{\sum_{g\in G}\chi(g)\,T_n(g)}{|G|}.
  $$
  Choosing $c_i=(-1)^{d_i}$ gives the alternating trace in degrees $d_i$.
* If $\chi\circ\sigma^n\ne\chi$, then $\sum_g\chi(g)T_n(g)=0$.
  This test depends on the exponent. A character moved by $\sigma$ can
  become invariant under a higher power.

For a commutative geometric component group, $\rho_i(g)$ represents
pullback by $g$ and $F_i$ represents geometric Frobenius. The inverse on
$g$ in $T_n$ goes with the factor $\chi(g)$ in the numerator. These
identities concern linear actions. Applying them to compactly supported
cohomology also requires the finiteness and covariance hypotheses above
and a geometric comparison of twisted traces with point counts.

## Sources and derivation

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
  **111** (2010), pp. 137–138, §§8.1.5–6, and p. 140, Proposition 8.1.13
  and the finite extension formula following it,
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Laumon–Ngô, *Le lemme fondamental pour les groupes unitaires*, Annals of
  Mathematics **168** (2008), pp. 569–571, Appendix A.3, Lemma A.3.2(i)
  and its proof, `laumon-ngo-2008-unitary-published`, SHA-256
  `b14685da6398b182796dfe6174ff2267e52a8ee3743a380dbc35fabcf546268f`.

The first identity sums the projector calculation of
`Langlands.Representation.Finite.CharacterTrace` over the degrees.
The split component action of the appendix extends to a normalizing
automorphism as in the invariant character setting of Ngô. The second
identity is a further algebraic consequence of twisted conjugacy
invariance of $T_n$. Both identities allow arbitrary scalar weights.
