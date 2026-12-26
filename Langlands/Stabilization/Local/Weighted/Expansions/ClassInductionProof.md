# Proof of the scalar induction of logarithmic class sums

The theorem `classInduction` proves `ClassInductionStatement` at arbitrary
universe levels `u` (the Euclidean space `E`) and `v` (the local field `F`).
It formalizes the calculation in the proof of the lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.10 ("Termes
$\rho_J$ et induction"), printed pp. 297–299: the expansion (2) on p. 297 of
$\rho^{\tilde G}_J(\gamma^{\tilde M},a)$ over the induced orbital generators,
the factorization (3) of $m(\alpha,v_j\eta)\operatorname{sgn}(\alpha,v_j\eta)$,
the substitution of II.1.7(11) and the volume identity
$mm'_\beta=d^{\tilde G}_{\tilde R}(\tilde M,\tilde L_\beta)m_\beta$ on p. 298,
the equality $u_\alpha(a)=u_\beta(a)$ and the regrouping by
$\tilde L$ at the top of p. 299. The second part of the statement is the
version for roots with a common positive denominator, which the Library uses
for the "Variante" at the end of p. 299.

The proof reuses three results: `liftWeight` (`LiftWeightStatement`) for one
upper basis, the reindexing lemma `LeviRootRestriction.sum_lifts` and the
recovery lemma `LeviRootRestriction.basis_image` from the module
`LeviRootRestrictionProof` (which proves `LeviRootRestrictionStatement`), and
`powerChart` (`PowerChartStatement`) for the rational case.

## Normalization

- Coroots have **pairing one**, $\langle\alpha_i,\check\alpha_i\rangle=1$, as
  on p. 297. In `OrbitProjection`, `IsNormalizedCoroot (χ α) (c α)` makes
  `c α` the pairing-one coroot of the upper root `α` in
  $\mathcal A^{\tilde G}_{\tilde M}$ (`D.aM ⊓ D.aGᗮ`), and
  `IsNormalizedCoroot (ψ β) (D.b β)` does the same for the lower root `β`
  with `D.b β` in $\mathcal A^{\tilde G}_{\tilde R}$.
- The orbit vectors `ρ α` (upper) and `τ β` (lower) are real multiples of
  these coroots, like the vectors $\rho(\alpha_i,v_j\eta)$ and
  $\rho(\beta_i,u\eta)$ of p. 297, and the field `proj` is relation II.1.7(11):
  `ρ α` is the sum of the orthogonal projections to
  $\mathcal A^{\tilde G}_{\tilde M}$ of the `τ β` over the lower roots `β`
  restricting to `α`.
- `basisWeight χ ρ A` is the Euclidean volume of the vectors `ρ α`, `α ∈ A`
  (square root of the Gram determinant), times the product of the signs of
  `χ α (ρ α)`. This is the term
  $m(\alpha,\gamma)\operatorname{sgn}(\alpha,\gamma)$ of II.3.2(5), in the
  form (3) on p. 297. `basisWeight ψ τ B` is the same term for a lower basis.
- `descentD D.aG D.aR D.aM L` is the Euclidean coefficient
  $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$, computed with the same
  measures. The last display on p. 298 prints
  $d^{\tilde G}_{\tilde M}(\tilde M,\tilde L_\beta)$; the display before it,
  p. 299 and the lemma have $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$,
  which is the coefficient used here.
- The logarithmic factor of a root $\alpha$ at $a$ is
  $\log|\alpha(a)-\alpha(a)^{-1}|_F$ with the residue-normalized absolute value
  (`basisProduct`). For roots $m/N$ with common denominator $N$ it is
  `rationalLog F N m a`, the same expression for the representative
  `rationalEval` of the rational character, which is defined through the
  exponential near one. Restriction of characters from $A_{\tilde R}$ to
  $A_{\tilde M}$ is `integralPull D.M`, and `torusMap D.M` is the
  corresponding homomorphism from the torus with character lattice `I → ℤ`
  to the torus with character lattice `K → ℤ`.

## The proof

**One upper basis (`OrbitProjection.weight`).** Let `A` be a root basis of
`D.T` of rank `D.n`. The fields `upper`, `basis`, `lower` and `proj` of
`OrbitProjection`, restricted to `A`, together with `D.realizes` (which puts
each lower coroot in $\mathcal A_{\tilde R}\cap\mathcal A_{\tilde G}^\perp$)
and the inclusions `D.hGM` and `D.hMR`, are the hypotheses of the second part
of `liftWeight`. It gives that `descentD D.aG D.aR D.aM (liftLevi D.aR D.b B)`
is nonzero for every lift `B ∈ rootLifts D.S (integralPull D.M) A`, and that
`basisWeight χ ρ A` is the sum over these lifts of this coefficient times
`basisWeight ψ τ B`. This is the computation of p. 298 ending in
$m(\alpha,v_j\eta)\operatorname{sgn}(\alpha,v_j\eta)=\sum_{\beta\in
J'_\alpha}d^{\tilde G}_{\tilde R}(\tilde M,\tilde L_\beta)
m(\beta,u\eta)\operatorname{sgn}(\beta,u\eta)$, with
`liftLevi D.aR D.b B` the space $\mathcal A_{\tilde L_\beta}$.

**Weighted sums (`OrbitProjection.weighted`).** Let `x` be complex factors on
the upper roots and `y` factors on the lower roots with
`x (integralPull D.M β) = y β` for every `β ∈ D.S`. Expand each term of
$\sum_{A}\mathrm{basisWeight}(A)\prod_{\alpha\in A}x_\alpha$, over the bases
`A` of `D.T` with lattice `J`, by the previous step. A lift `B` of `A` maps
bijectively onto `A` under restriction (`mem_rootLifts`), so
`Finset.prod_image` gives $\prod_{\alpha\in A}x_\alpha=\prod_{\beta\in B}y_\beta$;
this is $u_\alpha(a)=u_\beta(a)$ on p. 299. The result is a double sum over
`A` and its lifts `B` of the summand
$w(B)=d(\mathrm{liftLevi}\,B)\,\mathrm{basisWeight}(B)\prod_{\beta\in B}y_\beta$,
which depends on `B` alone. The nonvanishing from the first step is the
hypothesis of `LeviRootRestriction.sum_lifts`, which rewrites this double sum
as the sum over `L ∈ D.levis`, over the lower classes `J' ∈ D.above L J`, and
over the bases `B` of `D.lower L` with lattice `J'`. For such a `B`,
`LeviRootRestriction.basis_image` gives `liftLevi D.aR D.b B = L`, so
$d(\mathrm{liftLevi}\,B)=d(L)$ factors out of the inner sum
(`Finset.mul_sum`). This is the regrouping on p. 299.

**Integral roots.** Unfolding `classSum` evaluates both sides at `a` as such
weighted sums, with `x α` the logarithmic factor of `α` at `a` and `y β` that
of `β` at `torusMap D.M a`. By `eval_torusMap`,
`eval β (torusMap D.M a) = eval (integralPull D.M β) a`, so the factors agree
and `OrbitProjection.weighted` gives the equality for every `a`.

**Common denominator (`rationalLog_torusMap`).** Fix `N > 0`. For a lower
root `β`, the identity
`rationalLog F N (integralPull D.M β) a = rationalLog F N β (torusMap D.M a)`
holds for `a` near one. By `powerChart`, the power map $P(t)=t^N$ satisfies
`map P (𝓝 1) = 𝓝 1`, so it suffices to prove the identity at $a=t^N$ for `t`
near one. `powerChart` also gives, near one,
`rationalEval F (m / N) (t ^ N) = eval m t` on both tori. The homomorphism
`torusMap D.M` is continuous, being a product of integer powers of the
coordinates in each component, and sends `1` to `1`, so the second identity
can be pulled back along it. As `torusMap D.M (t ^ N) = (torusMap D.M t) ^ N`
(`map_pow`), both sides become the integral factors of the previous case at
`t`, which agree by `eval_torusMap`. The intersection of these neighbourhoods
over the finite set `D.S` (`eventually_all_finset`) is a neighbourhood of one
on which all lower factors agree with the restricted upper ones. There,
unfolding `rationalClassSum` and applying `OrbitProjection.weighted` with the
rational factors gives the second assertion.
