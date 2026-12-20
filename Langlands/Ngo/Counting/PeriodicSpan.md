# Locally periodic semilinear descent

Let $k$ be finite of order $q$ and $\Omega$ an algebraically closed extension. An additive map $T$ on an $\Omega$-vector space satisfies `PeriodicFrobenius` if it carries $av$ to $a^q T(v)$ and every vector has a positive period. The periods may depend on the vectors. The fixed vectors span the space over $\Omega$, without a dimension bound. Every nonzero $T$-stable subspace therefore contains a nonzero fixed vector.

To prove the spanning assertion, suppose a linear functional $\varphi$ vanishes on fixed vectors. For $T^nv=v$, embed the degree $n$ extension $E/k$ in $\Omega$. The orbit sum of $av$ over $n$ iterates is fixed for every $a\in E$. Evaluating the functional gives
\[
\sum_{i=0}^{n-1}\varphi(T^iv)a^{q^i}=0.
\]
The $n$ field embeddings occurring here are distinct. Their linear independence forces every coefficient to vanish, including $\varphi(v)$. This rules out a proper span by separation with linear functionals. Restriction to a stable subspace preserves both hypotheses, giving the nonzero fixed vector assertion.

This is an auxiliary form of finite-field descent for the arithmetic of twisted points, motivated by the use of Frobenius traces over finite extensions in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.3. The proof uses independence of field embeddings directly.
