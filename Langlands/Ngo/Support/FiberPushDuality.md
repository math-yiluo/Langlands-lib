# Dual characterization of the homology push

This is a derived comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.4, pp. 117–118. In particular it allows one to study the endomorphisms induced by integer multiplication on geometric fibres through ordinary cohomology.

Let $X$ and $Y$ be smooth separated schemes of finite type and pure dimensions $d$ and $e$ over a separably closed field of positive characteristic different from $\ell$. For any morphism $f:X\to Y$ consider a map $v$ from $R\Gamma_c(X,\mathbf 1(d)[2d])$ to $R\Gamma_c(Y,\mathbf 1(e)[2e])$ in the bounded constructible category on the point.

`FiberPushDualityStatement` asserts that `IsHomologyPush` for $f,v$ is equivalent to
$$
\langle f^*x,z\rangle_X=\langle x,H^{-i}(v)z\rangle_Y
$$
for every integer $i$, class $x\in H^i(Y,\mathbf 1)$ and homology class $z\in H_i(X)$. Here `fiberDual` evaluates the class by tensoring with the shifted Tate source and using the smooth orientation and compact adjunction. The push condition requires $v$ to come from a coefficient map on $Y$ via compact composition and to preserve smooth traces. There is no properness assumption on $f$.

The converse concerns morphisms of complexes over the point, where the graded pieces detect morphisms. It makes no such assertion over a varying base.
