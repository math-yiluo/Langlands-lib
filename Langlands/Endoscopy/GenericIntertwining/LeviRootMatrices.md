# Levi action in an upper triangular matrix realization

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 154–155,
computes the determinant of the Levi part of a parameter from its action
on absolute root lines. `LeviRootMatricesStatement` gives a version for
upper triangular matrices, allowing a nonzero strictly upper triangular part.

Let the coordinates of a defining representation have weights $\xi_i$ in an
additive abelian group $T$. Let $Y$ have a basis $B_a$ indexed by a finite
subset $s$ of $T$, and identify $Y$ with a subspace of complex matrices by an
injective linear map $R$. Assume that each nonzero entry $(i,k)$ of $R(B_a)$
has $\xi_i-\xi_k=a$. For example, a classical absolute root vector may have a
second entry paired with the first by the defining form. Only the weight of
each entry matters here.

Fix a torus evaluation $\tau:T\to\mathbf C^\times$ and an invertible upper
triangular matrix $U$ with diagonal $\tau(\xi_i)$. Suppose that an endomorphism
$A$ of $Y$ acts by
$$
R(Ax)=U R(j P j^{-1}x) U^{-1},
$$
where $P$ is an automorphism of a complex vector space $Z$ and $j:Z\simeq Y$
is a linear isomorphism. Then `LiftScalar.LeviPart` holds. In particular
$A=m(jPj^{-1})$ where $m$ admits an upper triangular basis with diagonal
$\tau(a)$, $a\in s$, each index used once. In the intended application $P$ is
the pinned action and $s$ is the set of absolute coroots of a dual weight.
The statement assumes the indicated matrix realization and choice of flag.
