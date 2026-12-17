# Geometric decomposition from pure perverse cohomology

Let $X$ be a separated scheme of finite type over a finite field $k$.
Take $\ell$ invertible in $k$ and fix an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$. For a
bounded constructible complex $K$ on $X$ and $w\in\mathbf R$,
`GradedPure` means that every middle perverse cohomology object
${}^pH^i(K)$ is arithmetically pure of weight $w+i$. This tests its
underlying complex by Weil realization, using the dual bound for the
lower weight inequality.

Under this hypothesis `GeometricSplittingStatement` asserts that $K$
and all its upper and lower perverse truncations are arithmetically
pure of weight $w$. Let $L$ be the pullback of $K$ to
$\bar X=X\times_k\bar k$. The connecting maps of `VanishingSteps`
for $L$ are zero. For any integers $a,b$ bounding $K$ below and above
in the perverse structure, there is an isomorphism on $\bar X$

$$
L\simeq \bigoplus_{i\in[a,b]\cap\mathbf Z} {}^pH^i(L)[-i].
$$

This formulation combines the sufficiency argument of Theorem 5.4.1
with the geometric vanishing argument in Theorem 5.4.5 of Beilinson,
Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
pp. 141–142. It assumes the graded purity condition of Corollary 5.4.4.
The converse implication from purity of $K$ to graded purity is a
separate assertion. The isomorphism is existential and geometric.
No arithmetic splitting or simplicity of the summands is asserted.
