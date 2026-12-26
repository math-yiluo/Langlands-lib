# Integration of an action on a pullback

`ActionIntegralStatement` is a functoriality lemma for the integration in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.2,
printed pp. 116–117. It isolates the operation of acting on a pulled back
complex and integrating in the smooth parameter. The group law plays no
role here.

Work on separated finite type schemes over a field of positive
characteristic different from the prime $\ell$, with bounded constructible
$\overline{\mathbf Q}_\ell$-complexes. Let $g:X\to S$ be smooth of
relative dimension $d$. Write $T_X=\mathbf1_X(d)[2d]$ and
$H_g=g_!T_X$. For $A$ on $S$ and an endomorphism $a$ of $g^*A$,
`projectedEnd` on $H_g\otimes A$ is obtained by the projection formula
from $g_!(1_{T_X}\otimes a)$. It is invertible if $a$ is. Composing
with the smooth trace on the first factor gives `actionIntegral`, denoted
by $I_g(a):H_g\otimes A\to A$.

* If $v:A\to B$ intertwines $a$ with an endomorphism $b$ of $g^*B$ after
  pullback, then $v I_g(a)=I_g(b)(1\otimes v)$.
* Let $g=h f$ with $f:X\to Y$ arbitrary and $h:Y\to S$ smooth
  of relative dimension $e$. Suppose that $a$ corresponds
  to $f^*b$ for an endomorphism $b$ of $h^*A$ under the pullback
  composition isomorphism `actionTriangle`. For a homology push
  $u:H_g\to H_h$ in the sense of `IsHomologyPush`,
  $I_g(a)=I_h(b)(u\otimes 1)$.

For an action on a family these are the compatibilities needed to pass
from a symmetry to its action on the integral and to restrict the acting
group. Identifying a particular endomorphism on the pullback with the
change of product coordinates is a separate comparison.
