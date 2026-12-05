# The composite of two rank-one intertwiners as an averaged integral

The rank-one case of Kazhdan–Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), Theorem I.2.6 (printed pp. 67–68, PDF pp. 34–35) needs the
composite \(I_s(Q)I_s(X)\) of the standard intertwiners of two lifts
\(g_1,g_2\) of a simple reflection \(s=(i,i+1)\), with \(Q=X^{g_2}\).

The source computes it with a case analysis of Hilbert symbols. This module
avoids that analysis. It averages over representatives of
\(F^\times/F^{\times n}\) and uses the orthogonality of the symbol. After
averaging, only the classes where the torus element of the rank-one Bruhat
decomposition is central remain. There its action on scalar values is the
explicit character of `KPPrincipalSeriesCharacter.scalarValue_kpTorusPowerSection_mul`
(module `Langlands.Covering.KazhdanPatterson.KPRankOneWeylLifts`).

Notation: \(\tilde u(t)\) and \(\tilde u^-(u)\) are the upper and lower
power lifts of the root, \(S\) denotes scalar values, \(\chi\) is the root
power character of \((i,i+1)\), and \(\varepsilon\) the faithful
coefficient character.

## Pointwise identities

- `KPPrincipalSeriesCharacter.scalarValue_inv_mul_inv_mul`: the inner
  point of the composite. For lifts \(g_1,g_2\) of the reflection,
  \(S(g_2^{-1}\tilde u(u)g_1^{-1}\tilde u(t))=
  \varepsilon(g_1g_2)^{-1}S(\tilde u^-(u)\tilde u(t))\).
- `KPPrincipalSeriesCharacter.scalarValue_symm_mul_eq`: the rank-one
  Bruhat decomposition on scalar values. For \(t\ne0\) and
  \(p=1+ut\ne0\),
  \(S(\tilde u^-(u)\tilde u(t))=S(W_{-t/p}W_t\,\tilde u^-(u/p))\).
- `KPPrincipalSeriesCharacter.scalarValue_symm_mul_dilate`: the dilated
  inner integrand
  \(S(\tilde u^-(d^{-1}u)\tilde u(dt))=
  \varepsilon(H(p^{-1},d))\,S(W_{-t/p}W_t\,\tilde u^-(d^{-1}u/p))\).
  The pairing \(H\) is skew.
- `KPPrincipalSeriesCharacter.scalarValue_kpSimpleWeylTorus_of_inv_eq_pow`:
  the central collapse. If \(p^{-1}=w^n\), then
  \(S(W_{-t/p}W_t\,y)=|w|^n\chi(w)S(y)\).
- `KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector`,
  `valuation_inv_mul_le_iff`,
  `KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector_dilate`:
  the unramified section at \(z\) of a test vector of level \(N\) (module
  `Langlands.Covering.KazhdanPatterson.KPRankOneTestVectors`). At
  \(m\,\tilde u^-(y)\) it is the Iwasawa multiplier at \(m\) times
  \(S_f(m)\) when \(v(y)\le v(\varpi)^N\), and \(0\) otherwise.
  Dilating \(y\) by \(d^{-1}\) shifts the level by the order of \(d\).

## The chamber formula

`kpIntertwiningRegularizingFactor_simpleSwap`: the regularizing factor of
the simple reflection is the reciprocal Euler factor `kpInverseTateFactor`
of its root.

`kpCanonicalScalarFamily_simpleSwap_eq_integral`: let \(z\) be in the
convergence chamber of the reflection. The canonical scalar map of a lift
\(g\) at \(z\) (module
`Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`) is that
factor times the absolutely convergent integral
\(\int_F S(g^{-1}\tilde u(t)x)\,dt\). The canonical map is given by a
regularized family with the normalized measure. On the chamber the family
is the regularizing factor times the integral intertwiner, and the
normalized measure is the pushforward of \(\mu_F\) along the root
coordinate.

`kpCanonicalScalarFamily_dilate_eq_integral`: the canonical map of \(g_2\)
at the point \(g_1^{-1}\tilde u(dt)\), multiplied by \(|d|\), is the
integral of the dilated inner integrand over \(u\). This is the chamber
formula with the substitution \(u\mapsto d^{-1}u\).

## Orthogonality and averaging

`sum_pairing_representatives`: let \(R\) be a set of representatives of
\(F^\times/F^{\times n}\). Assume the radical of \(H\) in the first
variable is \(F^{\times n}\). Then \(\sum_{d\in R}\varepsilon(H(x,d))\) is
\(|R|\) for \(x\in F^{\times n}\) and \(0\) otherwise. If \(x\) is not an
\(n\)-th power, some \(b\) has \(H(x,b)\ne1\). Multiplying the
representatives by \(b\) permutes the classes, so the sum is multiplied
by \(\varepsilon(H(x,b))\ne1\).

`kpPowerClassWeight n χ p` is \(|w|^n\chi(w)\) for a chosen
\(w\in F^\times\) with \(pw^n=1\) if there is one, and \(0\) otherwise.
When \(\chi\) is trivial on the \(n\)-th roots of unity the value does not
depend on the choice (`kpPowerClassWeight_eq`, module
`Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals`).

- `sum_dilate_integrand_eq`: the averaged dilated integrand at a point
  \(u\) with \(1+ut\ne0\). Only the classes with
  \((1+ut)^{-1}\in F^{\times n}\) survive. The sum over \(d\in R\) of the
  scalar values of the unramified sections of the test vectors equals
  \(|R|\,S_f(1)\) times the weight \(G_{\chi_z}(1+ut)\) times the
  indicator of \(v(u/(1+ut))\le v(\varpi)^M\).
- `sum_kpCanonicalScalarFamily_dilate`: the averaging theorem. Let \(z\) be
  in the chamber. For representatives \(d\in R\) take test vectors of
  levels \(N_d\) with \(N_d+\operatorname{ord}d=M\). Then
  \(\sum_{d\in R}|d|\,\kappa_{X,g_2}(z)(S_{f_{N_d}})(g_1^{-1}\tilde u(dt))\)
  equals \(L(\chi_z)^{-1}\varepsilon(g_1g_2)^{-1}|R|S_f(1)\) times
  \[
  \int_F G_{\chi_z}(1+ut)\,
     \mathbf 1\bigl[v(u/(1+ut))\le v(\varpi)^M\bigr]\,du .
  \]

## Auxiliary facts

- `residueAbs_uniformizer_lt_one`: \(|\varpi|<1\). It follows from the
  strict monotonicity of the normalized absolute value in the valuation,
  `residueAbs_lt_of_valuation_lt` (module
  `Langlands.Covering.KazhdanPatterson.KPSimpleCongruence`).
- `measure_singleton_eq_zero`: an additive Haar measure on a
  nonarchimedean local field has no atoms. A point lies in the balls
  \(\varpi^k\mathcal O\), whose measures \(|\varpi|^k\mu(\mathcal O)\)
  tend to \(0\).
