# Proof of absolute convergence of Jacquet integrals for discrete series inducing data

`cuspidalJacquetConvergence` proves `CuspidalJacquetConvergence` from `ArchimedeanCuspidalConvergenceStatement`, the convergence part of Wallach, *Real Reductive Groups II* (1992), Theorem 15.4.1 (§15.4.2). Its data are a Jacquet cell $c$ with long representative $w$ and Haar measure $\mu$ on its domain, a character $\chi$, a unitary Hilbert representation $\sigma$ of the zero Levi and a functional $\omega$ satisfying `SmoothWhittaker`. The theorem gives a real $t$ such that, for every exponent $\nu$ in `P.positiveConeTranslate t` and every smooth section $F$ of the normalized induced representation, the Jacquet integrand

$$
z\mapsto \omega\bigl(F(z^{-1}w)\bigr)\,\chi(z)^{-1}
$$

is integrable on the domain of $c$. The real $t$ does not depend on $F$ or $\nu$.

The Lean proof uses only some of the hypotheses. From `GenericCell` it uses the three fields `opposite` ($c$'s opposite subgroup is the opposite radical $\bar N$ of $P$), `continuous` and `unitary` (of $\chi$). It also uses unitarity of $\sigma$ and the continuity field of `SmoothWhittaker`. Cuspidality of $P$, the discrete series and irreducibility hypotheses, the other fields of `GenericCell` and the equivariance and nonvanishing of $\omega$ are not used. The estimate below bounds the Levi factor crudely by a power of $e^{2\rho_P(H)}$, and the cone translate $t$ absorbs that power.

Notation: for $m\in\bar N$, $H(m)$ is `P.inductionSplitCoord m`, $k(m)$ and $s(m)$ are the compact and inducing parts of the Iwasawa decomposition $m=k(m)s(m)$, and $m_0(m)$ is the zero Levi component of the Levi part of $s(m)$.

## Growth of the functional along the opposite radical

`exists_norm_dual_zeroLeviPart_inv_le` gives a finite set $W$ of words in the zero Levi algebra $\mathfrak m$, a constant $C\ge 0$ and $r\in\mathbb N$ such that for all $m\in\bar N$ and smooth $x$

$$
\bigl|\omega\bigl(\sigma(m_0(m))^{-1}x\bigr)\bigr|\le C\bigl(1+e^{2\rho_P(H(m))}\bigr)^r\sum_{u\in W}\|D_u x\|.
$$

`exists_norm_action_le` (module `ArchimedeanCuspidalWhittakerGrowth`) bounds the left side by derivatives of $x$ along the words of a finite set $S$ transformed by $\operatorname{Ad}(m_0(m))$. Each transformed letter is expanded in a basis $b$ of $\mathfrak m$. Its coordinates are bounded by its norm in the ambient algebra (`Module.Basis.exists_sum_abs_repr_le_norm`). That norm is at most a constant times $1+e^{2\rho_P(H(m))}$ by `exists_norm_ad_zeroLeviPart_le` (module `ArchimedeanCuspidalLeviGrowth`); elements of $\mathfrak m$ lie in the Levi algebra by `mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero`. `seminorm_iteratedLieDerivativeFrechet_append_le` with the norm as seminorm turns this into the stated bound. $W$ is the set of basis words of the lengths occurring in $S$, and $r$ is the maximal length.

## The integrand

- `continuous_norm_derivative` and `continuous_integrand`: the integrand and the norms $g\mapsto\|D_uF(g)\|$ are continuous. The proof uses joint continuity of translation on smooth sections (`continuous_smoothInductionTranslation`), the continuity of evaluating derivatives at $1$ (`continuous_derivative_one`) and of $\omega$ at $1$ (`SmoothWhittaker.continuous_eval`), and the continuity of $\chi$.
- `exists_bound_compact`: for fixed $g$, $\sum_{u\in W}\|D_uF(gk)\|$ is bounded on the maximal compact subgroup.
- `norm_integrand_eq`: if $m=w^{-1}z^{-1}w$, then

$$
|\text{integrand}(z)|=e^{-\operatorname{Re}\nu(H(m))-\rho_P(H(m))}\,\bigl|\omega\bigl(\sigma(m_0(m))^{-1}F(w\,k(m))\bigr)\bigr|.
$$

  This follows from $z^{-1}w=w\,k(m)\,s(m)$, the transformation law of $F$ under the inducing subgroup (`apply_mul_inducing_of_mem_normalizedInductionSmooth`, `inducingRep_apply`) and $|\chi|=1$.

## Geometry of the domain

Assume $c$'s opposite subgroup is $\bar N$. Then $m=w^{-1}z^{-1}w$ lies in $\bar N$ for every $z$ in the domain (`conj_inv_mem`). Let $a$ be the exponential of `P.regularElement`. `domainConj` is conjugation of the domain by $waw^{-1}$, a topological group automorphism $\theta$; it preserves the domain by `opposite_conj_mem`. `domainConj_iterate` shows that $\theta^j(z)$ corresponds to $a^jma^{-j}$, the $j$-th step of the ray conjugation `oppositeRayConj` from `OppositeXiIntegrability`. `exists_compact_core` gives a compact set $K$ that contains $z$ whenever $m$ lies in the compact log ball `oppositeLogBall`.

`exists_map_iterate` gives a real $\alpha$ with $\theta^{j}_*\mu=e^{j\alpha}\mu$ for $j\ge 1$, where $\alpha=-\log$ `mulEquivHaarChar` $\theta$. The domain is closed in $G$ (`isClosed_domain`, from `coverNbar_id` and `isClosed_nilradicalSubgroup`). Hence it is locally compact, second countable and metrizable, using `RealReductiveGroup.locallyCompactSpace`, `secondCountableTopology` and the embedding `isEmbedding_complexMatrixRealization`. So the Haar measure is regular and `mulEquivHaarChar_smul_map` applies.

## The convergence estimate

`exists_integrable_integrand` carries out the estimate. Take $W,C,r$ as above, $\alpha$ as above, and $\delta>0$, $B$ from `exists_splitCoord_lower_on_oppositeShell`. Put $A'=2(|\alpha|+1)/\delta$ and $A=2r+A'$, and let $t$ be given by `exists_positive_shiftedExponent` for $A$. For $\nu$ in `P.positiveConeTranslate t`, the trace dual $N$ of $\operatorname{Re}\nu-(A-1)\rho_P$ is positive on the positive roots. So it contracts $\bar N$ (`tendsto_oppositeSplitConj`), and `nonneg_height_of_contracted` gives $\operatorname{Re}\nu(H(m))\ge(A-1)\rho_P(H(m))$. With the bound $D$ of `exists_bound_compact` at $g=w$ and $(1+e^{2y})^r\le 2^re^{2r\max(y,0)}$ (`one_add_exp_pow_le`), the formula for the integrand gives

$$
|\text{integrand}(z)|\le K_0\,e^{-A\rho_P(H(m))+2r\max(\rho_P(H(m)),0)},\qquad K_0=C\,D\,2^r.
$$

Each $m$ enters the log ball at a first integer time (`exists_oppositeRay_mem_logBall`). If that time is $0$, then $z\in K$. If it is $j+1$, then $\theta^{j+1}(z)\in K$, and `exists_splitCoord_lower_on_oppositeShell` gives $\rho_P(H(m))\ge\delta(j+1)/2-B$. In both signs of $\rho_P(H(m))$ (`exponent_le`), the exponent is then at most $A'B+2r|B|-(j+1)A'\delta/2$. With $K_0\le e^{K_0}$ the integrand is at most $\exp\bigl(K_0+A'B+2r|B|-(j+1)b\bigr)$ with $b=A'\delta/2=|\alpha|+1>\alpha$. The exponential cover lemma `integrable_of_exp_cover` from `ArchimedeanWeylConvergence`, applied to $\|\text{integrand}\|$, the maps $\theta^{j+1}$ and the rates $\alpha<b$, gives integrability of the norm. Hence the integrand is integrable.

`cuspidalJacquetConvergence` applies this to the fields `opposite`, `continuous` and `unitary` of `GenericCell`, the unitarity of $\sigma$ and the hypothesis `SmoothWhittaker`.
