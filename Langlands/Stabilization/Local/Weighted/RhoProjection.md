# Proof of the regrouping laws for projected root coefficients

`rhoProjectionLaws` proves `RhoProjectionLaws`, the finite regrouping used
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4 (2) and II.1.5, printed pp. 192–196. Write $p_a$ for
`restrictedRoot a`, the orthogonal projection onto $a$, and

$$
r(\delta)=\sum_{\beta\in R,\ p_a\beta=\delta}p_a\rho(\beta),
\qquad
r_0(\delta)=\sum_{\beta\in J,\ p_a\beta=\delta}p_a c(\beta)
$$

for `projectedRho a roots ρ` and `projectedRho a indiv c`, where
`IndivisibleSystem R J` and `IndivisibleSystem T I` hold and every nonzero
$p_a\beta$ with $\beta\in R$ lies in $T$.

## Auxiliary facts

Private lemmas record that $p_a$ commutes with finite sums, with real and
natural scalar multiples, and sends $0$ to $0$; these are `map_sum`,
`map_smul`, `map_nsmul` and `map_zero` for the continuous linear map
`a.orthogonalProjectionOnto`. For $b\le a$ the identity $p_b(p_a x)=p_b x$
is Mathlib's `Submodule.orthogonalProjectionOnto_starProjection_of_le`.
Membership in `positiveMultiples R β` is unfolded to
$\gamma\in R$ and $\gamma=n\beta$ with $n\ge 1$.

## Root lines

If $\rho(\beta)=t_\beta\beta$ for all $\beta\in R$, each summand of
$r(\alpha)$ is $t_\beta\,p_a\beta=t_\beta\alpha$. Hence $r(\alpha)$ lies in
the submodule $\mathbb R\alpha$ (`Submodule.sum_mem`), and
`Submodule.mem_span_singleton` produces the scalar. No hypothesis on the
partitions is used.

## Nested subspaces

Let $b\le a$ and $0\ne\alpha\in b$. By linearity and $p_bp_a=p_b$,
$p_b r(\delta)=\sum_{\beta\in R,\ p_a\beta=\delta}p_b\rho(\beta)$.
`Finset.sum_fiberwise_eq_sum_filter` combines the sum over
$\delta\in T$ with $p_b\delta=\alpha$ into one sum over the
$\beta\in R$ with $p_a\beta\in T$ and $p_b(p_a\beta)=\alpha$. Since
$p_b(p_a\beta)=p_b\beta$, this index set is
$\{\beta\in R: p_b\beta=\alpha\}$: if $p_b\beta=\alpha$ then
$p_a\beta\neq0$, as otherwise $\alpha=p_b 0=0$, so $p_a\beta\in T$.
This gives the direct sum `projectedRho b roots ρ α`.

## Sums over positive multiples

Fix $\alpha\in I$; then $\alpha\neq 0$ because $I\subseteq T$ and
$0\notin T$. Write $P=\mathbb Z_{>0}\alpha\cap T$ for
`positiveMultiples T α`. The fibrewise identity turns the two sums over
$\delta\in P$ into

$$
\sum_{\gamma\in R,\ p_a\gamma\in P}p_a\rho(\gamma)
\quad\text{and}\quad
\sum_{\beta\in J,\ p_a\beta\in P}p_a c(\beta).
$$

By hypothesis and linearity,
$p_a c(\beta)=\sum_{\gamma\in R\cap\mathbb Z_{>0}\beta}p_a\rho(\gamma)$ for
$\beta\in J$. The sets $R\cap\mathbb Z_{>0}\beta$, $\beta\in J$, are
pairwise disjoint by uniqueness in the partition of $R$, so
`Finset.sum_biUnion` writes the second sum over their union with
$p_a\beta\in P$. It remains to show this union is
$\{\gamma\in R: p_a\gamma\in P\}$.

- If $p_a\beta=m\alpha\in T$ and $\gamma=n\beta\in R$ with $m,n\ge1$,
  then $p_a\gamma=(nm)\alpha$. This is nonzero since $\alpha\neq0$, so it
  lies in $T$ and hence in $P$.
- Conversely let $\gamma\in R$ with $p_a\gamma\in P$, and let $\beta\in J$
  be the indivisible root with $\gamma=n\beta$, $n\ge1$. Then
  $p_a\gamma=n\,p_a\beta$, so $p_a\beta\neq0$ because $0\notin T$, and
  $p_a\beta\in T$. Let $\alpha'\in I$ be the indivisible element with
  $p_a\beta=k\alpha'$, $k\ge1$. Then $p_a\gamma=(nk)\alpha'$, so $p_a\gamma$
  is a positive multiple of both $\alpha'$ and $\alpha$. Uniqueness in the
  partition of $T$ gives $\alpha'=\alpha$, hence $p_a\beta\in P$.

The two sums are therefore equal, and the sum of $r(\delta)-r_0(\delta)$
over $\delta\in P$ vanishes.
