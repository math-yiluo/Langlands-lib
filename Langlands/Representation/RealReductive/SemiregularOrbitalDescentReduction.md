# Construction of a common test for simultaneous descent

`semiregularOrbitalDescentReduction` proves `SemiregularOrbitalDescentReductionStatement`. It assumes the two-Cartan descent, rank-one measure comparison and signed denominator comparison named there.

Write $E=\mathfrak h\cap{}^0\mathfrak g$ and $K(Y)=Y-\operatorname{Im}\alpha(Y)T$. Centralizer descent at the common projection of the two cover points supplies two measures on the connected centralizer quotients. The comparison of those measures with the normalized model integrals supplies two nonzero scalars $a,a'$ and an injective real linear map $j$ on the rank-one space. Let $D$ and $b$ denote the common smooth factor and relative scalar from the denominator comparison. All these choices precede the choice of group test.

For a compactly supported Schwartz test $f$, use its smoothness to descend it to a smooth compactly supported ambient test $F$. With $q(x,z)=x^2-|z|^2$, `exists_slice_test` takes

$$
\phi(Y,w)=a D(Y,q(w))F(K(Y)+j(w)).
$$

The quadratic form is smooth in real coordinates. For compact support, the map $(Y,w)\mapsto(Y,K(Y)+j(w))$ is an injective linear map between finite-dimensional real spaces, hence a closed embedding. The support lies in the preimage of the product of the first projection of the closed support of $D$ with the closed support of $F$. That product is compact. This argument also bounds the redundant coordinate along $T$.

`orbitIntegral_pull_quadratic` uses `rankOneQuadraticForm_ae_eq` on the fiber measure restricted to the orbit. Thus the factor $aD(Y,q(w))$ pulls out of either normalized integral at a representative $p$ as $aD(Y,q(p))$. The axial representatives have quadratic values $t^2$ and $-t^2$ respectively.

The two maps into the Cartan algebras are continuous and send zero to zero. Pull back the neighborhoods from centralizer descent along these maps and intersect them with the denominator comparison neighborhood. For nonzero $t$ there, regularity on the two covers implies group regularity by `isRegular_of_mem_rhoCoverRegularSet` and the one-dimensional root space theorem. Substitute the descent and measure identities. On the first axis the signed denominator contributes $tD(Y,t^2)$. On the second it contributes $b|t|D(Y,-t^2)$. Multiplying the second invariant integral by $a/(ba')$ therefore gives the required normalization with the very same $\phi$.
