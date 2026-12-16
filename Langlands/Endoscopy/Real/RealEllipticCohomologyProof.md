# Sign and circle coordinates for real twisted cohomology

`realEllipticCohomology` proves `RealEllipticCohomologyStatement`. Every class has a unique representative of the form
$$
  (s,(t,1)), \qquad s\in\{\pm1\}^{m+1},\quad t\in (S^1)^m.
$$
The point coordinate fixed to one is indexed by `none`, where the diagram involution acts by inversion. In particular, when $m=0$ only a single sign remains.

The calculation uses the pair and conjugation formulas on p. 20 of Kaletha, *On the local Langlands conjectures for disconnected groups* (`kaletha-disconnected-2210-02519-v2`), in the convention of `RealEllipticCohomologyStatement`. The application to real twisted endoscopy is in the setting of AGIKMS, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). The proof derives the coordinates directly from the cycle equations for the product of norm-one tori.

## Uniqueness

Since `comparison` is a homomorphism, `comparison_injective` computes its kernel. If the class of $(s,(t,1))$ is trivial, `classOf_eq_one` expresses this pair as a boundary. Its cocycle entries are $g_i\overline{g_i}$, whose real parts are positive by `boundary_pos`. This rules out $-1$ at every index. On each of the first $m$ factors the point entry of the boundary is $g_i/g_i=1$ by `boundary_fixed`, so $t_i=1$ as well. Both boundary lemmas in `RealEllipticFourierStatement` follow from the boundary formula alone.

## Existence

Choose a cycle $p=(z,\delta)$ representing the given class. In `normalize`, use `CompactBinary.complex_square` to choose complex units $g_i$ satisfying $g_i^2=z_i$ on the first $m$ factors and $g_*^2=\delta_*$ on the last factor. Divide $p$ by the boundary of $g$ to obtain a cycle $q=(z',\delta')$ in the same class by `classOf_eq`.

On a fixed factor, the cocycle equation $z_i\overline{z_i}^{-1}=1$ gives $z_i=\overline{z_i}$. Thus
$$
  (g_i\overline{g_i})^2 = z_i\overline{z_i}=z_i^2,
  \qquad z'_i=\frac{z_i}{g_i\overline{g_i}}=(z'_i)^{-1}.
$$
On the last factor the point entry of the boundary is $g_*^2$, so $\delta'_* = 1$. The second cycle equation $\theta(z')\delta'=z'\sigma(\delta')$ there reduces to $(z'_*)^{-1}=z'_*$. Now `ellipticSigns_range` gives a sign tuple representing $z'$.

At each fixed factor, `fixed_norm` cancels $z'_i$ in that same second equation to obtain $\delta'_i\overline{\delta'_i}=1$. Taking the square root of its squared norm gives $|\delta'_i|=1$. Hence `comparison_surjective` can take these entries as the circle tuple $t$. Padding it by one recovers $\delta'$ exactly, so the representative produced by `comparison` is $q$ before passing to the quotient.
