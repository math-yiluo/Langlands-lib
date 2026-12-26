# Evaluating the norm and obtaining a regular norm

The theorem `regularNormTensor` proves `RegularNormTensorStatement`. The
evaluation formula is a direct computation. The regularity conclusions
are obtained by applying `regularNormCharacters` twice, first on $T$ and
then on the image of the norm.

**Evaluation formula.** `eval_conjugate` shows
$q\bigl(m(\sigma)\,q^{-1}(x)\bigr)=\sigma(x)$ for $\sigma\in\operatorname{Aut}_K(E)$
and $x\in E^\times$. The action is moved through $q$ by equivariance,
`Rep.hom_comm_apply`, and $q\circ q^{-1}$ is the identity
(`q.inv_hom_id`). `pair_tmul` computes `TorusNorm.pairTensor` on a pure
tensor: contraction with $\varphi$ followed by the right unit isomorphism
sends $a\otimes d$ to $\varphi(d)\cdot q(a)$ in the additive notation of
$E^\times$.

In `eval_norm`, the coordinates $t$ and $t^{-1}$ cancel, and the norm of
$q^{-1}(x)\otimes d$ is expanded as the sum over $g\in G$ of
$g\,q^{-1}(x)\otimes g\,d$. The contraction is moved inside the sum, and
the sum is reindexed along the bijection $m$ by `Fintype.sum_equiv`. The
summand at $\sigma$ is $\varphi(m(\sigma)d)\cdot\sigma(x)$ by the two
computations above. Under `Additive.ofMul`, integer multiples are
powers (`ofMul_zpow`) and the sum is the product (`ofMul_prod`). This
is the asserted value `monomial (fun σ => (φ (D.ρ (m σ) d)).down) x`.

**Exponent tuples.** `normPoint_one` gives $P_d(1)=0$, because the
tensor $q^{-1}(1)\otimes d$ is zero. `exponent_ne_zero` shows that a
nonzero form $\varphi$ admits $d$ whose exponent tuple
$\sigma\mapsto\varphi(m(\sigma)d)$ is nonzero. Otherwise its value at the
identity automorphism, $\varphi(d)$, would vanish for every $d$.

**Openness, density and negation.** For each $i$, choose such a $d_i$
for $\varphi_i$. The map $P_{d_i}$ is continuous at one by hypothesis,
sends one to zero, and satisfies
$\chi_{\varphi_i}\circ P_{d_i}=m_{n_i}$ with $n_i\neq0$ by the evaluation
formula. These are the hypotheses of the second part of
`regularNormCharacters` for $T$, which gives openness, density and
stability under negation of the regular set.

**A regular norm.** Let $H$ be the range of the additive map
$y\mapsto t(Ny)$ on the tensor module $M\otimes D$, with the subspace
topology of $T$. Each
$P_d$ takes values in $H$, since $P_d(x)=t\bigl(N(q^{-1}(x)\otimes d)\bigr)$.
The restrictions of the characters to $H$ are continuous. The maps
$P_{d_i}$ viewed with values in $H$ are continuous at one by
`tendsto_subtype_rng`, send one to zero and give the same evaluations.
Applying `regularNormCharacters` to $H$ gives a dense, hence nonempty,
regular subset of $H$. A point of it has the form $t(Ny)$ for some
tensor $y$, and it avoids every kernel. This $y$ witnesses the last
assertion.
