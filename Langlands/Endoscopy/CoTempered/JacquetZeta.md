# Zeta comparison for the two outer intervals

Write $n=2\alpha+1$, $d=2x+1$, $t=2y+1$, $k=(t-d)/2$, and $z=q^{-\mu}$. The weights in `jacquetEuler` are doubled. At doubles $a,b$ it represents $1-zq^{-s-(a+b)/2}$, the reciprocal zeta factor. `jacquetInterval` multiplies the ratios of consecutive reciprocal factors for $k$ steps. `jacquetTerm` uses the two intervals $[-y,-x-1]$ and $[x,y-1]$ and the monomial from the gamma factors. Its exponent $t-d=2k$ is even, so the minus sign in the base agrees with the convention for `zetaTerm` without changing the product. When $d=t$ both intervals are empty and the monomial has exponent zero.

`JacquetZetaStatement` assumes the zeta calculation `InitialZetaStatement` of §7.3. For $q>1$, a finite multiset $X$ on the unit circle closed under inversion with multiplicity, positive $n$, and $2\le d\le t$ with $d\equiv t\pmod 2$, it asks for the identity of punctured germs

$$\prod_{i=0}^{n-1}\prod_{z\in X}\mathrm{jacquetTerm}(q,z,2i+1-n,d,t,s)
=\frac{\mathrm{zetaBlock}(q,X,n,t,s)}{\mathrm{zetaBlock}(q,X,n,d,s)}.$$

The trivial class $1$ must have multiplicity one if the Weil labels $b,\rho$ coincide and zero otherwise. The quotient must extend holomorphically to zero with value $-1$ exactly when $b=\rho$, $d\le n<t$ and $n\equiv d\pmod 2$, and value $1$ otherwise. Equality on a punctured neighborhood suffices for the same extension of the left side, including cases of apparent poles. The reduction of the original gamma quotient to this product and the construction of the spectral multiset are separate representation-theoretic inputs.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §7.4 pp. 130–131 from the two outer zeta intervals through the evaluation via Lemma 7.3.1 on p. 127.
