# Quotient measure and the integral subgroup

`Langlands.Stabilization.Descent.TamagawaQuotientStatement` formalizes the
integration step in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.12(3)–(5), pp. 905–906. The last map $g$ of
(3) has finite cokernel and open image. Counting on the first two groups of
(3) gives counting on the kernel of $g$. The following formulation uses a
fundamental domain to describe compatibility of the other two measures.

Let $g:A\to T$ be a measurable homomorphism of abelian groups with
measurable multiplication, countable kernel and measurable image $R$ of
finite index. Let $\mu,\nu$ be left invariant measures on $A,T$ respectively,
with $\nu$ finite. For a fundamental domain $D$ for the translation action
of $\ker g$ on $A$ with respect to $\mu$, assume

$$
g_*(\mu|_D)=\nu|_R.
$$

Then this equality holds for every such fundamental domain. Furthermore

$$
[T:R]\,\mu(D)=\nu(T),\qquad
\mu(K)=\int_T |\{a\in K:g(a)=t\}|\,d\nu(t)
$$

for each measurable subgroup $K$ of finite measure with measurable image.
The first formula accounts for the finite cokernel when passing from the
quotient to the full target. The second follows by summing translates of
$1_K$ over the kernel and integrating on $D$. It gives the fibre integral
used in `TamagawaVolumeStatement` for $K=E(I^\star,G;\mathfrak o^V)$.

The two numerical equalities use real measures. The domain has finite
measure by the normalization. Fibre cardinalities are `Nat.card`, hence
zero for infinite fibres, consistent with the real sum convention. The
application on p. 906 has finite fibres. Identifying the adelic groups,
providing a fundamental domain and verifying the normalization for their
measures are separate inputs.
