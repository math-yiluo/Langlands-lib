# The branch degree and the order of a deck transformation

Let $F$ be the finite separable branch field over $K=k((t))$ and let
$\Omega$ be an algebraically closed extension of $K$. Fix one embedding
$\alpha$ of $F$ into $\Omega$ over $K$. Suppose that for each such embedding
$\beta$ a unique deck element carries its reference point $P_\alpha$ to
$P_\beta$. By [`Branch.point_injective`](RotatingBranchEmbeddings.md),
distinct embeddings give distinct elements. By `Branch.fixed_iff` the image
is the stabilizer $I$ of the centre. `Branch.count` turns these facts into
a cardinality equality, and `Branch.degree` uses `AlgHom.card` to identify
the number of embeddings with $[F:K]$.

An automorphism $\sigma$ of $F$ over $K$ preserves integrality over $k[[t]]$,
so `Branch.integers` restricts it to the integral closure $A$. Suppose that
$g$ carries $P_\alpha$ to $P_{\alpha\circ\sigma}$. In `Branch.extend` the
two resulting maps from $\operatorname{Spec} A$ to $Z$ agree over the base
and agree after precomposition with the point defined by $\alpha$. This
point is dominant by injectivity of both ring maps $A\to F\to\Omega$.
Since $A$ is reduced and the cover is separated, the two maps agree everywhere.

Iterating this equality in `Branch.period` shows that $g^r$ carries
$P_\alpha$ to $P_{\alpha\circ\sigma^r}$. Taking $r$ to be the order of $g$
and using injectivity gives $\sigma^r=1$. When $\sigma$ has order $|I|$ and
$g\in I$, Lagrange's theorem gives the reverse divisibility. Thus $g^{-1}$
has order $|I|$ and its cyclic subgroup equals $I$ by `Branch.generates`.
