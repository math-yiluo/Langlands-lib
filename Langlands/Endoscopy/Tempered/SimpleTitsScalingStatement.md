# Scaling a simple Tits representative

`SimpleTitsScalingStatement` gives the rank-one calculation behind the change
of splitting in AGIKMS, Appendix D.3, proof of Lemma D.3.1, where the
rescaling by $b_\alpha$ is compared with a change of $a$-data. The statement
is derived using the root parametrizations of a split pinning.

Let $G$ be an affine group scheme over a characteristic zero field $K$, with
split pinning $p$. For any simple root $\alpha$ the Langlands–Shelstad
predicate `IsSimpleTitsElement` singles out exactly the pinned normalizer
point $n_p(\alpha)$. If a new pinning $q$ on the same based torus and root
datum has $X'_\alpha=b X_\alpha$ with $b\in K^\times$, then in $G(K)$
$$ n_q(\alpha)=\alpha^\vee(b)\,n_p(\alpha). $$
The coroot value here includes the inclusion of the torus in $G$. This
calculation only uses the change at the specified simple root.
