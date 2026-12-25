# Integrating the fibre count over the target

`Langlands.Stabilization.Descent.tamagawaQuotient` proves
`TamagawaQuotientStatement`, the measure calculation from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.12(3)–(5),
pp. 905–906. Throughout, $g:A\to T$ is the measurable homomorphism with
countable kernel and measurable image $g(A)$ of finite index, $D$ is a
fundamental domain for the translation action of $\ker g$ on $A$, and
$g_*(\mu|_D)=\nu|_{g(A)}$ is the given normalization.

**Independence of the domain.** For a measurable set $s\subseteq T$, the
indicator of $g^{-1}(s)$ is invariant under translation by $\ker g$. By
`MeasureTheory.IsFundamentalDomain.setLIntegral_eq` its nonnegative
integrals over two fundamental domains $D$ and $D'$ agree, so
$\mu(D\cap g^{-1}(s))=\mu(D'\cap g^{-1}(s))$ (the private lemma
`domain_push`). Hence $g_*(\mu|_{D'})=g_*(\mu|_D)=\nu|_{g(A)}$.

**Total volume.** Evaluating the normalization on all of $T$ gives
$\mu(D)=\nu(g(A))$. The index formula for a measurable subgroup of finite
index, `MeasureTheory.Subgroup.index_mul_measure`, gives
$[T:g(A)]\,\nu(g(A))=\nu(T)$; passing to real numbers (all quantities are
finite since $\nu$ is finite) gives $[T:g(A)]\,\mu(D)=\nu(T)$.

**Fibre integral.** Let $K$ be a measurable subgroup of $A$ with
$\mu(K)<\infty$ and $g(K)$ measurable.

- For each $x\in A$, $\gamma\mapsto\gamma x$ identifies the elements
  $\gamma\in\ker g$ with $\gamma x\in K$ with the fibre
  $\{a\in K: g(a)=g(x)\}$. The sum over the kernel of the translates of
  $1_K$ at $x$ is therefore the real fibre count (the private lemma
  `kernel_sum`); `tsum_const` makes this hold with the `Nat.card`
  convention also for infinite fibres.
- `MeasureTheory.IsFundamentalDomain.integral_eq_tsum''` unfolds
  $\int_A 1_K\,d\mu$ into the sum over $\gamma\in\ker g$ of
  $\int_D 1_K(\gamma x)\,d\mu(x)$. The analogous formula
  `lintegral_eq_tsum''` for the norm and $\mu(K)<\infty$ give the
  summability needed by `MeasureTheory.integral_tsum` to exchange sum and
  integral. Thus $\mu(K)=\int_D |\{a\in K:g(a)=g(x)\}|\,d\mu(x)$ (the
  private lemma `domain_count`).
- Every nonempty fibre of $g|_K$ is in bijection with $\ker(g|_K)$
  (`MonoidHom.fiberEquivKer`), so the fibre count on $T$ is the constant
  $|\ker(g|_K)|$ times the indicator of $g(K)$ (the private lemma
  `count_indicator`); it is strongly measurable because $g(K)$ is
  measurable.
- Pushing the integral over $D$ forward by $g$
  (`MeasureTheory.integral_map`) and using the normalization turns it into
  the integral over $g(A)$ for $\nu$. The fibres outside $g(A)$ are empty,
  so this is the integral over all of $T$, which is the last conclusion.

In the source the measure on $E(I^\star,G;\mathbb A_F/F)$ is defined to be
compatible with the sequence (3) and the counting measures on its first
two groups; the statement takes this compatibility as the normalization on
a fundamental domain, and the proof above only uses fundamental-domain
unfolding and the index formula.
