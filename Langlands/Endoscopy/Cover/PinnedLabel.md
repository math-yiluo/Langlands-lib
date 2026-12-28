# The common two-torsion label of the adapted pinnings

`PinnedLabelStatement` gives the matrix form of the correction and
choice independence in Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, §3.1, pp. 45–46, Lemma 3.1.2 and
(3.1.3). It starts with the common torus and the relative Weyl action.

Let $K$ be a separable closure of $F$ with Galois group $\Gamma$.
We are given a connected reductive $H$ over $F$ with affine, locally
finite type structure morphism and Galois pinning data $d$. On its
torus choose a finite reduced ambient split pairing, a base, and a
pinned dual realization of the ambient matrix L-group $L$ over
$\Gamma$. Assume `TwistData` for the cocharacter action, a lift to
pairing automorphisms and a locally constant matrix section $s$.
A subgroup $B$ of `L.group` has `IsDualGroupData` for $d$, the identity
map of $\Gamma$, the common dual torus embedding $j$ and some initial
root homomorphisms. This includes rationality of the splitting.

The matrix part $m_\sigma=n(\sigma_{H,G})s_\sigma$ of (3.1.1) is
locally constant, lies over $\sigma$ in $B$ and acts on the torus by
the given dual action. Use `pinnedChoice` for the maximal torus $T$
and its simply connected preimage $T_{\mathrm{sc}}$. For
$f:X_*(T_{\mathrm{sc}})\to X_*(T)$ there exist a basis $e$ lifting the
simple coroots of $d$ and a locally constant Galois permutation action
$\pi$ on it with the following property.

`HasCommonLabel` applies to all simple root families $U$ arising from
dual group data for this same $B,d,j$ and adapted at one to any weak
Chevalley family for the given simple lifts. At least one exists. For
each such $U$ there is exactly one pair $p=(z,c)$ in `HyperCocycle f`
satisfying `IsEndoscopicLabel`. Thus $z$ records the defect of $m$,
and conjugation by $m_\sigma$ carries the root map at $\pi(\sigma)^{-1}i$
to the one at $i$ with parameter multiplied by $c_\sigma(e_i)$.
The pair squares to one. Its cochain relation is $\partial c=\bar z$.

Any second such pair $(z',c')$ has $z'=z$ and
$$
c_\sigma^{-1}c'_\sigma=t\,\sigma(t^{-1}),\qquad
t\in\operatorname{Hom}(X_*(T_{\mathrm{sc}}),\mathbb C^\times),\quad t^2=1.
$$
This gives the ambiguity by two-torsion coboundaries in (3.1.3).
The two pairs also have the same image in `HyperClass f`, which allows
arbitrary adjoint coboundaries. Their evaluation characters into
$\mu_2$ agree after precomposition with the dual of the quotient map
to `HyperClass f`. This character comparison is on that dual subgroup
of `BarFundamental f`.
