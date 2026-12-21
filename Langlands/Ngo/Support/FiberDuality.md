# Ordinary cohomology and the dual of compact homology

Fix a prime $\ell$ and a separably closed field $K$ of positive characteristic different from $\ell$. Let $g:X\to\operatorname{Spec} K$ be smooth of pure relative dimension $d$, separated and of finite type. Write $F=\overline{\mathbf Q}_\ell$, $T=\mathbf 1_X(d)[2d]$ and $\Lambda_X=g_!T$.

`FiberDualityStatement` concerns the pairing
$$
H^i(X,F) \times H^{-i}(\Lambda_X)\longrightarrow F
$$
for every integer $i$. For an ordinary class $x:\mathbf 1_X\to\mathbf 1_X[i]$, `fiberDualMap` tensors $x$ on the left by $T$ and uses the unit, shift and smooth purity isomorphisms to obtain $T\to g^!(\mathbf 1[i])$. Its adjoint is a map $\Lambda_X\to\mathbf 1[i]$. The definition `fiberDual` composes it with a homology class $\mathbf 1[i]\to\Lambda_X$ and reads the resulting scalar. No trivialization of $T$ occurs in the pairing.

The resulting map from ordinary cohomology to the full $F$-linear dual of homology is bijective and additive. Precomposition on ordinary classes by the pullback `fiberScalar` of $c\in F$ multiplies the functional by $c$.

This is a derived calculation for the homology complex in Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 117, §7.4.1. It applies to smooth fibres including nonproper groups. The identification of degree one with the Tate module defined through torsion points requires a further comparison.
