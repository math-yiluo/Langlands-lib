# Support and occurrence in rational coordinates

`rationalTransport` proves `RationalTransportStatement`. Given a connected rational realization, one can test occurrence of an irreducible tensor in the normalized Jacquet module in either of two ways. One uses the literal images of the rational parabolic and Levi. The other uses a standard parabolic whose coordinates include a conjugation. Both use the same pullback of the ambient representation.

## Cuspidal support

Write $e:X=\mathbf G(F)\to G$ for the chart isomorphism. For a smooth irreducible $\pi$ on $G$ with carrier in universe `max (u+1) v`, pullback along $e$ preserves irreducibility. Apply `rationalCuspidalSeriesExistence` to $e^*\pi$ with the maximal split torus and generic cocharacter of the chart. The standard cocharacter, standard Levi intersection and relative root system theorems, together with closedness of the standard radicals and Levis, supply the remaining hypotheses. This proves `RationalRealization.exists_inSeries`. It gives a simple-root subset $I$ for which $e^*\pi$ is a subquotient of normalized induction from an irreducible cuspidal representation of the standard Levi. This step uses no choice of a classical parabolic system.

## Normalization and the two Levi coordinates

Write $a$ for the identification of the literal Levi image with the concrete Levi $M$, and $b$ for the identification of the standard Levi with $M$ via $e_x(y)=e(xyx^{-1})$. Van Dantzig's theorem supplies the nonarchimedean group structure on $G$ used in `ClassicalLevi.Occurs`. For the literal and standard triples $q,J$, respectively, the four natural isomorphisms of `RationalMaximal` give
$$
 a^*r_P\simeq r_q e^*,\qquad e^*i_P\simeq i_q a^*,\qquad
 b^*r_P\simeq r_J e^*,\qquad e^*i_P\simeq i_J b^*.
$$
Here $r$ and $i$ denote normalized Jacquet restriction and induction. The standard isomorphisms incorporate the natural correction from $e_x^*$ to $e^*$ by the action of $e(x^{-1})$, used in the reverse direction for induction. Applying `GroupTransport.closedRestrictCharacter_transport` to $e$ and $e_x$ gives the two equalities of radical Haar moduli with the respective pullbacks of the concrete modulus.

The scalar cocharacter $c$ has dynamic unipotent subgroup equal to the given geometric unipotent radical by `orientation`. With this equality and the radical hypothesis, `cocharacterEvaluation_pos_of_mem_restrictedRoots` gives $\beta(c)>0$ for every restricted root in the supplied presentation. This argument allows the split component to have further directions.

## Transporting an irreducible subquotient

For a topological group isomorphism $d:N\to M$ and an isomorphism $d^*A\simeq B$, the auxiliary lemma `constituent_iff` compares a representation $\tau$ in $A$ with $d^*\tau$ in $B$. Irreducibility is equivalent under pullback. A surjection from a subrepresentation of $A$ onto $\tau$ pulls back along $d$, and `IsSubquotient.of_equiv_left` transfers the resulting subquotient to $B$. Conversely, transfer a subquotient in $B$ to $d^*A$ and pull back along $d^{-1}$ using `IsSubquotient.of_comp_symm`. The action on the quotient recovers $\tau$ since $d(d^{-1}m)=m$.

Apply this lemma to `tensorAction`, the action of $\rho\boxtimes\sigma$ in the product coordinates on $M$. The component of `pointJacquetIso` at $\pi$ gives `ClassicalLevi.RationalData.occurs_point_iff` with $d=a$. The component of `standardJacquetIso` gives `occurs_standard_iff` with $d=b$. Neither direction requires finite length or semisimplicity.

The source context is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix C.1, pp. 165–167, and the first step of the proof of Lemma 7.2.3, p. 125 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). This comparison concerns the normalized functors and the occurrence test. Constructing the realization, treating disconnected groups and proving the temperedness criterion are separate questions.
