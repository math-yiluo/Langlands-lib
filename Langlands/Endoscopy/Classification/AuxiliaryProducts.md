# Normalized packet products in the restricted comparison

`AuxiliaryProductsStatement` is a deduction from the product expansion in the late local argument. The sources are Arthur, *The Endoscopic Classification of Representations*, §7.4, especially (7.4.7)–(7.4.16), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §8.4, (8.4.1)–(8.4.10). The calculation uses the component variable after translation by the Arthur element. It keeps the ordinary discrete trace on the left and the global orbit factor in the average on the right. The grouping by equality of restricted traces and the use of products of squares are derived criteria.

Fix `Γ` with number field in `Type`. At its finite auxiliary places `v` let $d_v$ be the index of the kind, two for the even orthogonal case and one otherwise. Write $a_v(j,y)$ for the pairing on occurrence $j$ evaluated on the localization of the global component $y$, and $T_v(j,t_v)$ for its character on an identity-supported test. The normalized product is

$$
 P_y(t)=\prod_v\left(d_v^{-1}\sum_j a_v(j,y)T_v(j,t_v)\right).
$$

The first assertion expands this as $\sum_π (n a(π,y))T(π,t)$, where $n=\prod_v d_v^{-1}$, $π$ ranges over tuples of occurrences, and $a,T$ are the respective products. Under `Γ.Rows` each auxiliary packet has injective labels and the specified determinant action. For a tuple $π$ let $m(π)$ count tuples having the same restricted character at every place. This is positive, and the sum of their pairings is $m(π)a(π,y)$ for every $y$. Distinct determinant twists with identical restrictions contribute separately.

For the last implication `LocalSystem.PacketPrior` supplies, at every key in `GlobalCase`, regular right invariant distinguished Haar measure, a globalization, and a `PacketStage`. The latter includes `Rows`, regular right invariant auxiliary Haar measures, the matching decomposition at the shifted origin, an ordinary discrete Hecke compression over `Γ.E`, and a test map taking tuples of supported squares to the additive closure of adelic squares. It assumes the restricted comparison after removal of the proper terms

$$
 M(f,t)=\frac{m_{\rm glob}}{|S|}\sum_{y\in S}\epsilon(y) D_y(f)\, b P_y(t)
$$

for all the test tuples, with $S$ the global component subgroup, the restricted pair-factor character $\epsilon$, a supplied distinguished distribution family $D$, and a fixed real $b>0$. The data only require functions for $D_y$. Any treatment of the remaining places, including real places, must justify the assumed formula and square property. The auxiliary coefficients of `packetSlice` are $a(π,y)$ and its traces are $bnT(π,t)$. Its zero `main` field plays no role in the comparison. The actual left side uses the whole specified discrete compression. The initial labels given by trivial auxiliary characters can be replaced by the prescribed tuples.

The conclusion is `LocalSystem.ProductPrior` with label universe that of the occurrences and auxiliary test universe that of the local points. This removes the need to supply an expansion and a selected restriction class as separate hypotheses. Establishing the comparison, identifying local groups at the indicated places and realizing the test map are outside this deduction. In particular the stage over the block field alone does not realize a unitary group over its fixed field. No packet unitarity, final comparison or exhaustion identity is used in the hypotheses.
