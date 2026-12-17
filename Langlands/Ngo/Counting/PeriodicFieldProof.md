# Periodic scalar descent by independence of embeddings

`Langlands.Ngo.Counting.periodicField` proves `PeriodicFieldStatement`, the scalar step for the comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145.

Choose the locally constant quotient $v$ to the cyclic group of order $n$ given by `IsFrobeniusLift`. Its kernel contains inertia, so the fixed field $D$ of this kernel embeds into $U$. The $n$th power of Frobenius fixes $D$. If two of its powers with exponents in $[0,n)$ agree there, their quotient fixes $D$ and hence belongs to the kernel by the Galois correspondence for closed subgroups. Applying $v$ gives equality of exponents modulo $n$, hence equality. Via $j$ these powers give distinct embeddings $\zeta_i:D\to E$.

Suppose $\sigma^n x=x$. The sum of the first $n$ conjugates of $x j(d)$ is fixed by $\sigma$ for every $d\in D$, so it lies in $j(U)$. Choose a $U$-linear retraction $r$ of $j$ and put $\psi=1-jr$. Applying $\psi$ to the sum gives
$$
\sum_{i=0}^{n-1}\psi(\sigma^i x)\zeta_i(d)=0.
$$
Independence of the distinct multiplicative homomorphisms forces each coefficient to vanish. In particular $x=j(r(x))$. This works even when the characteristic divides $n$. Equivariance and injectivity of $j$ then identify the period condition on $x$ with the condition on its preimage.
