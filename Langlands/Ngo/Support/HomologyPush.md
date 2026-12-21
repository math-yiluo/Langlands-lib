# Covariance of relative homology on smooth schemes

Let $g:X\to S$ and $h:Y\to S$ be smooth of pure relative dimensions $d,e$ and let $f:X\to Y$ satisfy $hf=g$. All the schemes are separated of finite type over a field of positive characteristic different from the prime $\ell$. Use $\overline{\mathbf Q}_\ell$ coefficients and write $T_X=\mathbf 1_X(d)[2d]$, $T_Y=\mathbf 1_Y(e)[2e]$.

`IsHomologyPush` imposes two conditions on $u:\Lambda_g\to\Lambda_h$.

* It is the compact composition isomorphism $g_!T_X\simeq h_!f_!T_X$ followed by $h_!t$ for a morphism $t:f_!T_X\to T_Y$ on $Y$.
* It preserves traces, so $\operatorname{Tr}_h\circ u=\operatorname{Tr}_g$.

`HomologyPushStatement` gives existence and uniqueness of $u$, the identity law, and the composition law for a further map to a smooth $S$-scheme of pure relative dimension. The maps between the smooth schemes may be arbitrary over $S$.

This is a derived input to Ngô, *Le lemme fondamental pour les algèbres de Lie*, pp. 117–118, §§7.4.1–7.4.4. In particular integer multiplication on a smooth group scheme over $S$ induces an endomorphism of its homology complex. Computing the action on cohomology requires more than functoriality.
