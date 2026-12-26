# The compact adjoint of an external product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117, applies Künneth to the Tate source of the action trace. `ProperExternalClassStatement` computes a homogeneous external product at the intermediate stage of compact base change, before applying a trace.

Let $X,Y,Z$ be proper over a field $K$ of positive characteristic distinct from the prime $\ell$. Let $p:Z\to X$, $q:Z\to Y$ exhibit the product over $K$, with $q$ proper. Write $a_W$ for the map from $W$ to the point and $T_W=\mathbf1_W(d)[2d]$ for the Tate source with $\overline{\mathbf Q}_\ell$ coefficients, where $d\ge 0$. Fix $r:p^*T_X\simeq T_Z$ and $t:T_X\simeq\mathbf1_X[2d]$. Use $s$ on $Z$ obtained by $r^{-1}$, pullback of $t$ and the unit and shift comparisons.

Take ordinary classes $x$ on $X$ of degree $k=2d+i$ and $y$ on $Y$ of degree $m$. Put $z=p^*x\,q^*y$ in degree $k+m$, applying $q^*y$ first in shifted composition. Write $a=b_t(x):\mathbf1[-i]\to a_{X!}T_X$ and $b=b_s(z):\mathbf1[-(i+m)]\to a_{Z!}T_Z$ as in `traceCupClass`. After identifying the target of $b$ with $a_{Y!}q_!T_Z$, the result is the proper adjoint along $a_Y$ of the following map, with the canonical source identification understood.
$$
\mathbf1_Y[-(i+m)]\simeq\mathbf1_Y[-m][-i]
 \xrightarrow{\bar y[-i]}\mathbf1_Y[-i]\simeq a_Y^*(\mathbf1[-i])
 \xrightarrow{a_Y^*a}a_Y^*a_{X!}T_X
 \longrightarrow q_!p^*T_X\xrightarrow{q_!r}q_!T_Z.
$$
Here $\bar y$ denotes $y$ with the shift moved to the source by adjunction. The unlabeled arrow is compact base change. The formula follows from transitivity of proper adjunction, compatibility of its units with base change and the order of shifts in the cup product. The same $r$ appears in the trivialization and the last arrow. No compatibility with a trace is required of $r$.
