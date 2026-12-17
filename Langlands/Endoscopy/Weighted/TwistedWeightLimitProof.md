# Proof of the regular limit and common-shift invariance of the twisted weight

`Langlands.Endoscopy.Weighted.twistedWeightLimit` proves
[`TwistedWeightLimitStatement`](TwistedWeightLimit.md). Let $R$ be a
[root set](../../LinearAlgebra/GMFamilies.md) in a finite-dimensional real
inner product space $E$ and $a$ a Levi space. The parameter
$\Lambda\in a^*$ stands for $\lambda=i\Lambda$. The proof shows four things.

1. The set `weightRegular R a` of $\Lambda$ with $\theta_P(i\Lambda)\ne0$ for
   every chamber $P$ is dense.
2. If the negatives $-H_P$ form a
   [positive orthogonal set](../../LinearAlgebra/GMFamilyOrthogonalSetLimitStatement.md),
   then $c_P(i\Lambda)=\exp(-i\Lambda(H_P))$ is an Arthur family.
3. Its sum $\sum_P c_P\theta_P^{-1}$ tends to `twistedWeight R a H` at zero
   through the regular set, and every function that agrees with the sum there
   and is continuous at zero takes this value at zero.
4. If $H'_P=z+H_P$ on every chamber, then `twistedWeight R a H'` equals
   `twistedWeight R a H`.

## Proof

**Density.** `dense_offWalls` applies `dense_nonzero_forms` to the
evaluations $\Lambda\mapsto\Lambda(\alpha|_a)$ at the nonzero restricted
roots. Each such evaluation is a nonzero functional on $a^*$: at the inner
product with $\alpha|_a$ it takes the value $\|\alpha|_a\|^2\ne0$. So the
parameters off the walls (`OffWalls R a`) are dense. At these parameters
every chamber denominator is nonzero by `theta_ne_zero_of_offWalls`. Hence
`dense_weightRegular` holds.

**The family.** `heightFamily_eq_exp_neg` rewrites the height family as
$\exp(i\Lambda(Y_P))$ with $Y=-H$. `isFamily_exp_of_orthogonal` shows that
the exponential family of a positive orthogonal set is an Arthur family.
This gives `isFamily_heightFamily`.

**The regular limit.** `smoothExtension`, the proof of Arthur's Lemma 17.1,
gives a smooth function $f$ on $a^*$ equal to the family sum `cM` wherever
every $\theta_P$ is nonzero. Within the regular set the sum therefore
agrees with $f$ near zero, and $f$ is continuous.
So the sum tends to $f(0)$ (`exists_tendsto_cM`). Density puts $0$ in the
closure of the regular set, so this filter is nontrivial. In the Hausdorff
space $\mathbb C$ the limit `limUnder` that defines `twistedWeight` is
then $f(0)$, and the sum tends to `twistedWeight R a H`. A function $g$
continuous at zero and equal to the sum on the regular set also tends to
$g(0)$ along the same filter. Uniqueness of limits gives
`twistedWeight R a H` $=g(0)$.

**Common shifts.** The family sum ranges only over the chambers. There
$H'_P=z+H_P$, so each term acquires the factor
$\exp(-i\Lambda(z))$, and `cM_heightFamily_shift` gives
$$
 \sum_P \frac{e^{-i\Lambda(H'_P)}}{\theta_P(i\Lambda)}
 =e^{-i\Lambda(z)}\sum_P \frac{e^{-i\Lambda(H_P)}}{\theta_P(i\Lambda)} .
$$
The factor is continuous in $\Lambda$ and equals $1$ at $\Lambda=0$. The
right side thus tends to $1\cdot$`twistedWeight R a H` through the regular
set. The left side has the same limit, which is `twistedWeight R a H'`
by the definition through `limUnder` on the same nontrivial filter. The
shifted heights need not form a positive orthogonal set, and their values
off the chambers play no role.

## Sources

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §2.2 and §2.3, p. 123
(`waldspurger-2009-twisted-weighted-fl`, PDF SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). In
§2.2 the value $c_{\tilde M}$ of a family is the value at $0$ of the smooth
function that equals $\sum_P c_P\theta_P^{-1}$ almost everywhere. In §2.3
the weight $v_{\tilde M}(x)$ is the value for the family
$v_P(\lambda,x)=\exp(-\lambda(H_P(x)))$. It is left invariant under
$M(F)$, which shifts all heights $H_P(x)$ by the same vector
$H_{\tilde M}(m)$. The last clause of the statement abstracts this
invariance to an arbitrary common shift of the heights on the chambers.

The smooth extension is J. Arthur, *An introduction to the trace formula*,
§17, Lemma 17.1, p. 94
(`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`). The
family $e^{\lambda(Y_P)}$ of a positive orthogonal set is from the same
section.
