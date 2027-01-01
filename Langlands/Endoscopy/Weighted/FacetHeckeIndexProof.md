# Common Hecke indices with prescribed central height

`heckeIndex` proves `HeckeIndexStatement` for a graded translation $m$
from $v$ to $v'$ in a single inherited chart. The construction follows
the choice of indices in Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées* (2009), §§3.7–3.9 and
the proof of Proposition 4.5, pp. 1779–1782. It uses the two-alcove
decomposition `Inherited.twoAlcoveBruhat` twice.

1. Choose an adapted base alcove at $v_0$ and lower alcoves at $v$ and
   $v'$. Decompose $m$ between these last two alcoves. By
   `Inherited.At.exists_index_lift_of_decomposition`, removing the outer
   fixers gives a lift $h$ of a motion $n$ with the prescribed root values
   at $v$. It preserves the valuation height of $m$, so the projection of
   $n v-v$ equals $b$. Write $m=h x$ with $x$ in the compact at $v$.
2. Pull the adapted direction back by the linear part of $n$ to choose
   the twisted alcove at $v$. Decompose $x$ between this alcove and the
   lower alcove at $v$. By `Inherited.At.exists_residual_indices_of_decomposition`,
   the middle motion $n'$ fixes $v$ and the reductions of the three factors,
   followed by the grade maps of $h$, give the specified maps on every grade.
3. `Inherited.exists_alcove_index` uses `alcoveStep` and `iwahoriWeylLift`
   to find motions $n_1,n_2$ carrying the base alcove to the lower and
   twisted alcoves at $v$. Split $n n_2$ by
   `Chart.Realizes.translation_mul_spherical`. Its displacement at $v_0$
   gives $l_4$ and the remaining factor $n_5$ fixes $v_0$. These are the
   final two entries of `Transport.Indexes`.
