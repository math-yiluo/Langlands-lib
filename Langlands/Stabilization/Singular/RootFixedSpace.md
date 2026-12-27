# Centralizing roots and tangent submodules

Let $i:T\to G$ be a homomorphism from a split torus to an affine group locally of finite type over a field $k$. Use the adjoint weights for this map. For $t\in T(k)$ the set `centralizingRoots i t` consists of all nonzero characters $\chi$ with nonzero weight space and $\chi(t)=1$.

`RootFixedSpaceStatement` identifies two tests on $t,s\in T(k)$,
$$\{\chi\in\Phi:\chi(t)=1\}=\{\chi\in\Phi:\chi(s)=1\}
\quad\Longleftrightarrow\quad
\operatorname{Lie} C_G(i(t))=\operatorname{Lie} C_G(i(s)).$$
Here $\Phi$ is the set of nonzero adjoint weights. On the right the submodules of the ambient tangent space are obtained from the scheme-theoretic centralizer functors on dual numbers. The assertion makes no smoothness claim about the centralizers.

This is an auxiliary comparison for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1 and Proposition 7.1. The latter uses the roots taking the value one to control centralizer dimension under reduction. The comparison here is over a single field and retains the actual subspaces. For a geometric maximal torus of a connected reductive group the nonzero weights are the absolute roots.
