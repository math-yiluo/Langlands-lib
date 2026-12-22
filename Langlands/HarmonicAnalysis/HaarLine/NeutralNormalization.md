# Haar measures and the normalized neutral orbital form

Use [source data](../../Endoscopy/SimultaneousTransfer/Source.md) `D : Source θ` over a nonarchimedean local field $F$, for an affine group scheme $G$ locally of finite type over $F$. In particular `D` gives connected reductivity, finite geometric outer order of $\theta$, a continuous character, regular models and compatible measures. For `p : Regular θ`, put $H=\texttt{neutralPoints (D.model p).i}$, the image in $G(F)$ of the rational points of the neutral centralizer in the regular model. All declarations are in `Langlands.HarmonicAnalysis.HaarLine.Source`.

This construction applies the Haar-line convention in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.2.4 pp. 34–35 and I.3.1 pp. 56–57, to the [nonarchimedean source forms](Nonarchimedean.md) with their given character and square-root discriminant. Source `moeglin-waldspurger-2016-twisted-stabilization-1` has SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## The quotient measure

Let $dg_0$ and $dh_0$ be `D.dg` and `(D.neutral p).dh`. For **any** Haar measures $dg,dh$ on $G(F),H$ put $a=c(dg,dg_0)$ and $b=c(dh,dh_0)$, using `haarScalarFactor`. `neutralAt D p dg dh` constructs an `OrbitMeasure` with subgroup measure $dh$ and quotient measure $(a/b)\nu_0$ where $\nu_0$ is `(D.neutral p).ν`. The neutral subgroup is closed by the given orbit data, so it is locally compact and second countable. Haar uniqueness transfers right invariance from $dh_0$ to $dh$, and [compatibility under a change of Haar measures](Quotient.md) supplies the Weil formula and right invariance on the quotient. `neutralAt_dh` and `neutralAt_measure` read off the measures. This step works in any characteristic and keeps the model fixed.

## The form on tests

Assume now `[CharZero F]` and `[IsAffineHom G.X.hom]`. `integrable_neutralAt` uses [properness](../../Endoscopy/SimultaneousTransfer/SemisimpleOrbitProper.md) for the semisimple model underlying `D.model p` and [integrability of the weighted restriction](../../Endoscopy/SimultaneousTransfer/WeightedIntegrable.md). Thus for any pair the weighted integral converges absolutely on all Schwartz–Bruhat tests, and `normalizedAt D p dg dh` defines the complex linear form obtained by multiplying the integral by `sqrtDiscriminant θ p.val`. The same two results give `D.Converges` for the original measures.

`normalizedAt_eq` applies the change of quotient measure pointwise and commutes the discriminant factor with $a/b$. As linear forms, the new normalized integral equals $a/b$ times `D.normalized` at $p$. `normalizedLine_apply_at` uses `normalizedLine_quotVec_of` to recover the new linear form on each test by evaluating the original quotient-line functional at the vector for $dg,dh$.

## The form with values in the neutral Haar line

`sourceTests D` is the existing source test family with the convergence proof supplied. Write $Q$ for its test quotient. `normalizedMes D p` gives a complex linear map

$$
 Q\otimes\operatorname{Mes}(G(F))\longrightarrow\operatorname{Mes}(H),\qquad
 [f]\otimes[dg]\longmapsto \texttt{normalizedAt}(D,p,dg,dh)(f)\,[dh].
$$

The map first takes the $dg_0$ coordinate, applies `Tests.eval p` on $Q$, then uses the inverse $dh_0$ coordinate. `normalizedMes_withMeasure` identifies the $dh_0$ coordinate with evaluation of `Tests.withMeasure` in the fixed `HaarFrame` for every ambient line vector. To prove the displayed rule `normalizedMes_tmul`, take that same coordinate. On the left `tests_withMeasure_vec` multiplies the original test class by $a$. On the right `normalizedAt_eq` contributes $a/b$ and the coordinate of $[dh]$ contributes $b$. Positivity of $b$ allows cancellation. Thus one map covers every choice of the two Haar measures on the given source and point.
