# Proof of the comparison of Aubert operators

Let $F$ be a nonarchimedean local field, $G$ a locally compact nonarchimedean group and `D : RationalRealization F G`. Write $X$ for the rational points of the connected reductive group in the chart and $e:X\to G$ for its topological group isomorphism. Pullback gives an isomorphism $e^*:K_0(G)\to K_0(X)$ on the exact Grothendieck groups of finite-length smooth complex representations.

## The operator and signed criterion

`RationalRealization.classMap_concreteOp` applies `GroupTransport.alternatingOperator_transport` with the identity equivalence on the simple roots. Its induced equivalence on finite subsets is the identity. For every subset, `mem_standard` identifies the three concrete subgroups with the images of the three rational subgroups. The standard decompositions and closed radicals give the two pairs of normalized functors. Their exactness and preservation of finite length come from `standardFinite` on $G$ and `canonicalStandardParabolicFiniteLength` on $X$. Thus on every virtual class we have
$$
 e^* A_G = A_X e^*,\qquad A_H=\sum_{J\subseteq S}(-1)^{|J|}i_J^H r_J^H,
$$
where $S$ is the set of simple relative roots and $i_J^H r_J^H$ applies normalized Jacquet restriction followed by normalized induction.

The condition `D.InSeries I π` requires $e^*\pi$ to be irreducible and to occur as a subquotient of normalized induction from an irreducible cuspidal representation of the standard Levi $M_I$. The proof of `isAubertDual_iff` keeps the same support index, series witness and finite-length proofs on both sides. Evaluate the operator identity on $[\pi]$. Moving the integer sign through pullback turns the rational equation into
$$
 e^*(A_G[\pi])=e^*((-1)^{|I|}[\sigma]).
$$
Injectivity of `pullbackEquiv` gives precisely the concrete equation. The theorem `rationalOperatorStatement` pairs this equivalence with the linear map identity.

## Sign conventions

Write $r$ for the number of simple roots. For a natural number $z$, put $a_z(J)=z+(r-|J|)$, as in `LocalGroup.ConnectedSystem.exponent`. Given finite-length proofs for $\pi,\sigma$, `isAubertDual_iff_sum` expresses the same criterion by the existence of $I$ with `D.InSeries I π` and
$$
 [\sigma]=(-1)^{a_z(I)}\sum_J(-1)^{a_z(J)}[i_J^G r_J^G\pi].
$$
The proof expands the operator using `alternatingOperator_ofRepresentation`. All terms have finite length by `inductionJacquet_hasFiniteLength`. Since both cardinalities are at most $r$, the exponent $a_z(I)+a_z(J)$ has the parity of $|I|+|J|$. Distributing the outside sign therefore gives $(-1)^{|I|} A_G[\pi]$. Multiplying twice by this support sign acts as the identity.

At $z=0$ this is the relative-rank sign convention of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B.1–B.2, pp. 156–158 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). In Theorem B.2.3(2) on p. 158 the outer exponent is $r-t$ with $t=|I|$, and the exponent for $P_J$ is $\dim(A_{M_J}/A_G)=r-|J|$. Here the witness concerns the single irreducible $e^*\pi$.

Taking `z = D.chart.centerRank`, the lemma `LocalGroup.RationalChart.exponent_eq` identifies each exponent with the rational character rank of the corresponding standard Levi. The calculation compares formulas for a given pair of classes. It neither constructs a dual representation nor uses exactness of the Aubert complex.

## Local groups

`nonarchimedean` transports the open subgroup basis along the chart. For `identity_isAubertDual_iff`, openness of the chosen identity subgroup of a `LocalGroup` gives local compactness. Apply the general criterion to representations of this subgroup. This makes no inference about descent from the ambient group or a common support for a reducible restriction.

`packet_isAubertDual_iff` takes an index $H$ of a packet table $B$, a realization of `(B.Y.group H).X` and two labels in `B.S.Irr H`. It applies the criterion to their chosen models. `LocalGroup.ConnectedSystem.length` gives the two length witnesses by irreducibility, so only the support and signed equation remain to be supplied.
