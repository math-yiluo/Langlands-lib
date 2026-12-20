# The outer variable in Iwasawa coordinates

`IwasawaChangeStatement` specializes the weight comparison in `FaceDescent`
to `CentralizerHeightData` over a nonarchimedean local field. It gives a
pointwise step in separating the variables of Arthur, *The local behaviour
of weighted orbital integrals*, §6 (6.1)–(6.2), pp. 250–251, for the
modified families of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195. The module states the
result without proof or a change of integration measure.

Let $j:D(F)\to G(F)$ be the homomorphism of the centralizer height data,
$x\in D(F)$ and $y\in G(F)$. Write $H'$ and $H$ for the twisted and
centralizer Iwasawa heights. Assume positivity of the negatives at
$j(x)y,j(x)$ and $x$ respectively, and the root, face and coefficient
conditions of `DescendModificationStatement`. The first conclusion gives
common face projections $p_Q$ of $H'(j(x)y)-H'(j(x))$. For any such
projections the modified weight at $j(x)y$ is the sum in `FaceDescent`,
with outer coefficients $f_Q(p_Q)$ and inner weights `retainedWeight`
at $H(x)$. Indeed `CentralizerHeightData.heightsUnder` supplies the
comparison at $j(x)$ and the difference of the twisted heights is signed.

Fix a twisted face $Q$ and a contributing Levi space $J$, and write
$B$ for `A.selected Q J`. For the larger twisted Levi use Iwasawa data
$T$ at the space of $Q$. The assumption `CoarseIwasawa` says that $Q$ is
a chamber there, the fine Levi factors embed with projected heights, and
each fine radical element above $Q$ factors as a $Q$-radical element
times a larger Levi element of height zero. Applying `height_eq` to a
fine Iwasawa decomposition shows that $T$ computes the projection to the
space of $Q$ at any group element.

Suppose $x=mnk$ with $k$ at the centralizer compact level, $j(mn)$ in
the product of the $Q$-radical and its Levi, and $mnm^{-1}$ in every
centralizer radical above $B$. Then the two factors in the summand satisfy

$$
 p_Q=H^T_Q(j(k)y),\qquad
 w_B(H(x),\alpha,t)=w_B(H(m),\alpha,t),
$$

where $w_B$ denotes `retainedWeight`. For the first identity, the left
factor $j(mn)$ adds the same Levi height in both terms of the projected
difference, and $j(k)$ is at the twisted compact level. For the second,
write $x=(mnm^{-1})mk$. Left multiplication by an element of the chamber
radical preserves the chamber height, and so does right multiplication by
$k$. The equality holds in every chamber of the selected Levi with the
same root corrections. These are implications for each factorization
satisfying the indicated subgroup conditions.
