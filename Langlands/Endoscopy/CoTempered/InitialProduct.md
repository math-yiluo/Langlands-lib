# Normalized Jacquet restriction and induction on a product

`InitialProductStatement` is the product calculation for a summand of the alternating operator. It is motivated by the tensor $Y\boxtimes\tau$ in `InitialChart.Match.Image`, for the Aubert argument of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. It follows from coinvariants, the product rule for the Haar half-character and the normalized product induction comparison.

Let $G,H$ be second-countable, locally compact nonarchimedean groups in the same universe $g$. Suppose $P=M\ltimes U$ in $G$ and $Q=N\ltimes V$ in $H$ are semidirect decompositions with $U,V$ closed. Take smooth complex representations $A,B$ of $G,H$ with spaces in universe $\max(g,r)$, for arbitrary $r$. Write $r_P,i_P$ for normalized Jacquet restriction and induction, and likewise for $Q$ and $P\times Q$.

There is an isomorphism of smooth representations of the product Levi

$$r_{P\times Q}(A\boxtimes B)\simeq r_P A\boxtimes r_Q B.$$

On the right the external tensor is pulled back along the canonical isomorphism from the subgroup of $G\times H$ to the product of the separate Levi subgroups. If the left quotients by $P$ and $Q$ are both compact, there is also an isomorphism of smooth representations of $G\times H$

$$i_{P\times Q}r_{P\times Q}(A\boxtimes B)\simeq i_P r_P A\boxtimes i_Q r_Q B.$$

Neither comparison requires irreducibility or finite length. The second one describes an individual term, before summation with signs.
