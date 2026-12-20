# Character change under rearrangement of standard data

`Langlands.Endoscopy.CoTempered.StandardParameterStatement` isolates the calculation with L-parameters in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120. The arrangement of the summands comes from Tadić, *On reducibility and unitarizability for classical p-adic groups, some general results*, Proposition 1.3, p. 429. This is a derived statement about representations of the Langlands group.

Work over a p-adic field $F$ and an extension $E$ in the common closure. A `Piece` is a degree and an L-representation of $W_E\times\mathrm{SL}_2(\mathbb C)$ in that degree. `Realizes` means that in one basis, for every element of this group, the given representation is block diagonal with the specified multiset of pieces. The enumeration and the identification of the disjoint union of the block bases with the full basis are existential. `character` takes the full matrix trace at a group element.

Write $x^*$ for `reflect c x`, the ordinary contragredient when $c$ is absent, and the contragredient after conjugation on the Weil variable when $c$ is a quadratic lift. Write $P(m)=m+m^*$ for `paired c m`. For a multiset $d$ of pairs $(e,x)$ of a real number and a piece, write $|d|$ for the multiset obtained by forgetting $e$. Let $d_u$ (`zeroPart`) retain just the pieces with $e=0$. Let $d_+$ (`positivePart`) retain $x$ for $e>0$, replace $x$ by $x^*$ for $e<0$, and omit the other entries. Multiplicities are retained throughout.

For any multiset $m$ of pieces, assume the following four direct sum presentations, where a representation on the right denotes a single block and a multiset denotes its direct sum.

$$
\beta\simeq |d|,\qquad \tau'\simeq \tau\oplus P(d_u),\qquad
\phi\simeq \tau\oplus P(m),\qquad
\phi'\simeq \tau'\oplus P(d_++m).
$$

Then at every $t$ in the Langlands group,
$$
\chi_{\phi'}(t)-\chi_\phi(t)=\chi_\beta(t)+\chi_{\beta^*}(t).
$$

In the application $d$ describes the added GL factor, $m$ the earlier GL data and $\tau,\tau'$ the two tempered parts. The calculation needs only the signs of the exponents and the four presentations. It does not assert that the presentations arise from an induction, that the pieces are essentially square-integrable parameters, or that $\tau,\tau'$ are tempered. The identity allows zero degrees, including an empty GL multiset. This module states the calculation.
