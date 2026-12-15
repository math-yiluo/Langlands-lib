# A bounded density for the linear trace on orbital matches

`KPMatchedTraceDensityStatement`, proved by `kpMatchedTraceDensity`, concerns a characteristic zero nonarchimedean local field, a determinant-twisted cover of $GL_r(F)$ with local splitting data, and a faithful coefficient character. Let $ν$ be covering Haar measure, $p$ the projection and $μ=p_*ν$. For an irreducible square-integrable linear representation $π$ there is a locally integrable function $θ$ upstairs with $|θ(g)|Δ(p(g))$ bounded on the regular semisimple locus. Every Schwartz–Bruhat pair satisfying `PowerTransfer.AveragedMatch` satisfies

$$
\int \widetilde f(g) θ(g)\,dν(g) = |n|_F^r\,\mathrm{tr}\,π_μ(f).
$$

In particular the tests may meet the singular locus. This trace formula for matches makes no assertion that $θ$ is the character of a representation.

Use a separate linear Haar measure agreeing with $ν$ on local sheets to construct the density by `kpRegularStarDensity`, with scalar $|n|_F^r$. The regular local value identity cancels this scalar against the power Jacobian in the denominator. Uniqueness of local values also gives the coefficient transformation law and vanishing on regular nonpowers. `kpStarDensityCovariance` gives conjugation invariance there from the invariant ordinary character values. Finally `PowerTransfer.integral_transfer` integrates the weighted root sum using the normalized orbital match. Both products are integrable by local integrability and compact support, and the ordinary character integral uses the pushforward measure $μ$.
