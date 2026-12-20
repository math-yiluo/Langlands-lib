# The proper torus coefficient in split rank one

`RankOneStatement` specializes the weights of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206, and Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1) on p. 124. This calculation concerns the scalar multiplying a proper trace. It is independent of any endoscopic coefficient $\iota(G,G')$ and of the evaluation of the trace itself.

## Matrix groups and actions

Over a number field $k$, work in $GL_2(\mathbb A_k)$, using the rational embedding for $GL_2(k)$, its determinant kernel $SL_2(k)$ and their diagonal tori. Both standard Borels have the same adelic upper unipotent subgroup. The signed antidiagonal $J$ has determinant one. The statement compares `pinned` on rational points with `Endoscopy.glTwist` for the identity field automorphism, and specifies the diagonal actions of conjugation by $J$ and of $\theta(g)=J{}^tg^{-1}J^{-1}$. The former reverses the entries and the latter reverses and inverts them.

`glTorus` uses the two real diagonal coordinates with the diagonal line as $\mathfrak a_G$. Write $s$ for the exchange of coordinates. The ordinary actions for the representatives $1,J$ are $1,s$. In the pinned case the elements represented are $\theta,J\theta$, with actions $-s,-1$. These are the linear actions obtained by writing the multiplicative diagonal laws additively. `slTorus` uses the first coordinate of $(x,-x)$ with $\mathfrak a_G=0$, giving actions $1,-1$. The `LeviDatum` definitions extend each second action to all elements outside the corresponding rational torus. Only values on twisted normalizers are used in the class calculation.

## Scalar calculation

For each of the three data, `TorusCalculation` asserts properness, rational normalizer index two, and membership of $1,J$ in the set of representatives of twisted normalizers. The determinant of $u-1$ on $\mathfrak a_M/\mathfrak a_G$ is zero at the first representative and $-2$ at the second. Every regular class equals the class of the second representative. For this class $q$ the assertion is

$$
  \mathrm{coefficient}(q)
  = \frac{|\{1\}|}{|S_2|}\,|\mathrm{classDet}(q)|^{-1}
  = \frac14.
$$

Here the torus has trivial Weyl group and $S_2$ permutes the two diagonal positions. The torus is the sole standard proper Levi in these rank-one examples, so no grouping of several associate standard Levis enters the comparison. Finally the pinned action on the diagonal line sends $(x,x)$ to $(-x,-x)$. The inverse `centralDeterminant` of negation on the real coordinate of this line is $1/2$, a separate normalization.
