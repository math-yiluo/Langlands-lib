# Fourier series on the imaginary torus: proof

The theorem `fourierSeries` in
`Langlands.Stabilization.Local.Schwartz.FourierSeriesProof` proves
`FourierSeriesStatement` of `Langlands.Stabilization.Local.Schwartz.FourierSeries`.
That statement covers Fourier synthesis, Fourier analysis and inversion on a
shifted contour for the imaginary torus of a full lattice. It is the Fourier
analysis behind the Schwartz functions of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VIII.1.7 (printed pp. 950–952). The page
of the statement explains the correspondence with the source.

The proof does not follow the source, which treats these facts as standard.
A basis of $V$ spanning $\Lambda$ turns the imaginary torus into the standard
torus $(S^1)^n$, written `Fin n → Circle`. Clauses 1 and 2 then follow from the
Fourier analysis of smooth functions on $(S^1)^n$ already in the Library, in the
modules `Langlands.HarmonicAnalysis.TorusFourierDecay`,
`Langlands.HarmonicAnalysis.TorusFourierSynthesis` and
`Langlands.HarmonicAnalysis.TorusFourierInversion`. Clause 3 follows from
clauses 1 and 2 applied to the restriction of $F$ to the contour. The
auxiliary declarations are in the namespace
`Langlands.Stabilization.Local.Schwartz.TorusCoordinates`. The three lemmas
`synthesis`, `analysis` and `contour_inversion` each take a basis
`b : Module.Basis (Fin n) ℝ V` and the hypothesis
`hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ`. `fourierSeries`
gets this basis by unpacking `FullLattice Λ`.

Of the Haar measure $\sigma$ the proof uses only two properties: invariance
under translation (`IsAddLeftInvariant`) and total mass $1$. It does not use
the uniqueness of Haar measure.

## Weighted bounds on $\mathbb Z^n$

Write $\|m\|$ for the sup norm of $m\in\mathbb Z^J$, with $J$ finite.

- `summable_of_bound`: if $a\ge0$ and $(1+\|m\|)^{2|J|}a(m)\le B$ for all $m$,
  then $a$ is summable. The proof compares $a$ with
  $B\prod_j(1+|m_j|)^{-2}$, which is summable by
  `summable_prod_one_add_abs_sq_inv`.
- `exists_weighted_bound`: suppose $\|c(m)\|$ is bounded and, for every
  coordinate $j$ and every $N$, $|m_j|^N\|c(m)\|$ is bounded. Then
  $(1+\|m\|)^K\|c(m)\|$ is bounded for every $K$. The proof uses
  $(1+\|m\|)^K\le 2^K(1+\sum_j|m_j|^K)$ (`one_add_norm_pow_le`).
- `rapidDecay_of_bound`: bounds of every order give the moment condition
  `Langlands.Analysis.PeriodicFourier.RapidDecay`, which says that
  $\|m\|^k\|c(m)\|$ is summable for every $k$. Apply `summable_of_bound` with
  the bound of order $2|J|+k$.
- `exists_coeff_bound`: for a smooth function $f$ on $(S^1)^J$ and a finite
  left-invariant measure, the coefficients satisfy
  $(1+\|m\|)^K|\hat f(m)|\le B$. This is
  `one_add_norm_pow_mul_norm_torusFourierCoeff_le`. It needs a common bound
  for $f$ and for its iterated partial derivatives
  $\partial_j^K f$, which comes from `exists_norm_le_of_isSmooth` and
  `isSmoothFiniteTorusFunction_iterate_torusPartialDeriv`.
- `torusSynthesis_count_eq`: for absolutely summable $c$, the Library's
  synthesis integral `torusSynthesis` against counting measure on
  $\mathbb Z^J$ is the series $\sum_m\chi_m(w)c(m)$. Here
  $\chi_m(w)=\prod_jw_j^{m_j}$ is `torusCharacter m w`.

## Coordinates on the lattice and on the torus

Let $b_1,\dots,b_n$ be the basis.

- `latticeVec b m` $=\sum_im_ib_i$. `latticeEquiv hb : (Fin n → ℤ) ≃ Λ` is the
  bijection $m\mapsto\sum_im_ib_i$. It is injective because the coordinates
  `b.repr` recover $m$. It is surjective because every element of the integer
  span is an integer combination of the $b_i$
  (`Submodule.mem_span_range_iff_exists_fun`). It commutes with negation
  (`latticeEquiv_neg`).
- `mem_periods_iff`: a linear form $\mu$ is a period, that is
  $\mu(\Lambda)\subset2\pi\mathbb Z$, if and only if
  $\mu(b_j)\in2\pi\mathbb Z$ for every $j$.
- `dualVec b x` $=\sum_jx_j\,b^*_j$ is the linear form with value $x_j$ on
  $b_j$, where $b^*_j$ is `b.coord j`. Every form equals `dualVec` of its
  values on the basis (`dualVec_basis_apply`). The map $x\mapsto$ `dualVec b x`
  is continuous for the topology of pointwise convergence on $V^*$, since each
  evaluation is a finite linear combination of the $x_j$
  (`continuous_dualVec`).
- `toCircle b t` $=(e^{i\mu(b_j)})_j$ for the chosen representative $\mu$ of
  $t$. By `toCircle_mk` any lift $\mu$ gives the same point, because two lifts
  differ by a period. `fromCircle b w` is the class of
  `dualVec b (fun j => arg w_j)`.
- `fromCircle_finiteTorusExp`: `fromCircle` sends $(e^{ix_j})_j$ to the class
  of `dualVec b x`. Indeed $\arg e^{ix_j}-x_j\in2\pi\mathbb Z$
  (`Circle.exp_eq_exp`), so the two forms differ by a period. It follows that
  the two maps are inverse to each other (`toCircle_fromCircle`,
  `fromCircle_toCircle`).
- `toCircle` is continuous because $V^*\to T$ is a quotient map and, by
  `toCircle_mk`, its composite with it is $\mu\mapsto(e^{i\mu(b_j)})_j$. This
  map is continuous since evaluations on $V^*$ are continuous.
  `fromCircle` is continuous because $x\mapsto(e^{ix_j})_j$ is a quotient map
  $\mathbb R^n\to(S^1)^n$ (`isOpenQuotientMap_finiteTorusExp`) and by
  `fromCircle_finiteTorusExp`. Together they form the homeomorphism
  `torusHomeo hb : RealTorus Λ ≃ₜ (Fin n → Circle)`.
- `toCircle_add`: addition on the imaginary torus becomes multiplication on
  $(S^1)^n$ (`finiteTorusExp_add`).
- `phase_latticeEquiv`: the phase of $\sum_im_ib_i$ is a character in these
  coordinates,
  $$\texttt{phase}\Bigl(\sum_im_ib_i\Bigr)(t)=\chi_m(\texttt{toCircle}\,b\,t).$$
  For a lift $\mu$ of $t$ the left side is
  $e^{i\sum_im_i\mu(b_i)}=\prod_i(e^{i\mu(b_i)})^{m_i}$ (`phase_mk`,
  `torusCharacter_finiteTorusExp`).

## The measure, coefficients, series and smoothness in coordinates

- `circleMeasure hb σ` is the image of $\sigma$ under `torusHomeo hb`. It is a
  probability measure (`isProbabilityMeasure_circleMeasure`). It is invariant
  under multiplication (`isMulLeftInvariant_circleMeasure`): by `toCircle_add`,
  multiplying by $g$ on $(S^1)^n$ corresponds to translating by
  `fromCircle b g` on the imaginary torus, and $\sigma$ is invariant under
  translations. Integrals against it are integrals against $\sigma$ of the
  composite with `toCircle` (`integral_circleMeasure`).
- `torusCoefficient_eq`: the coefficient of $F$ at $\sum_im_ib_i$ is the
  Library's coefficient `torusFourierCoeff` of $f=F\circ$`fromCircle` at $-m$:
  $$\int_TF(t)\,\texttt{phase}(-x)(t)\,d\sigma(t)
    =\int_{(S^1)^n}f(w)\,\chi_{-m}(w)\,d(\texttt{circleMeasure})(w).$$
  This uses `phase_latticeEquiv` and `latticeEquiv_neg`.
- `series_eq`: re-indexing the sum over $\Lambda$ by `latticeEquiv` gives
  `series c t` $=\sum_m\chi_m(\texttt{toCircle}\,b\,t)\,c(\sum_im_ib_i)$.
- `isSmooth_of_torusSmooth`: if `TorusSmooth F`, then $F\circ$`fromCircle`
  is smooth on $(S^1)^n$ in the Library's sense `IsSmoothFiniteTorusFunction`,
  meaning that its composite with $x\mapsto(e^{ix_j})_j$ is $C^\infty$ on
  $\mathbb R^n$. By `fromCircle_finiteTorusExp` this composite is
  $x\mapsto F[\sum_jx_jb^*_j]$, which is $C^\infty$ by `TorusSmooth` applied
  to the family $b^*_1,\dots,b^*_n$.
- `torusSmooth_of_isSmooth`: conversely, if $f$ is smooth on $(S^1)^n$, then
  $t\mapsto f(\texttt{toCircle}\,b\,t)$ satisfies `TorusSmooth`. For a family
  $e_1,\dots,e_m$ of forms, by `toCircle_mk`,
  $s\mapsto f(\texttt{toCircle}[\sum_is_ie_i])$ is the composite of
  $f\circ\exp$ with the linear map
  $s\mapsto(\sum_is_ie_i(b_j))_j$.
- `bound_of_rapidlyDecreasing`: if $c$ is `RapidlyDecreasing`, then
  $m\mapsto c(\sum_im_ib_i)$ has bounds of every order. Rapid decay with
  $l=0$, $N=0$ bounds $\|c\|$. Rapid decay with $l=b^*_j$ bounds
  $|m_j|^N\|c\|$, since $b^*_j(\sum_im_ib_i)=m_j$. Then apply
  `exists_weighted_bound`.
- `rapidlyDecreasing_of_bound`: conversely, bounds of every order give
  `RapidlyDecreasing c`. For a form $l$ put $A=\sum_j|l(b_j)|$. Then
  $|l(\sum_im_ib_i)|\le A(1+\|m\|)$, so
  $|l(x)|^N\|c(x)\|\le A^NB$ when $(1+\|m\|)^N\|c\|\le B$.

## Clauses 1 and 2

`synthesis` (clause 1). Let $c$ be rapidly decreasing and
$c'(m)=c(\sum_im_ib_i)$. Then $c'$ satisfies `RapidDecay`
(`bound_of_rapidlyDecreasing`, `rapidDecay_of_bound`), so in particular
$\sum_m\|c'(m)\|<\infty$.

- Summability: $|\texttt{phase}\,x\,t|=1$, so the family
  `phase x t * c x`, re-indexed by `latticeEquiv`, is dominated by $\|c'\|$.
- Smoothness: put $f(w)=\sum_m\chi_m(w)c'(m)$. By `torusSynthesis_count_eq`,
  $f$ is the synthesis integral of $c'$ against counting measure, so it is
  smooth by `isSmoothFiniteTorusFunction_torusSynthesis`. Here the moment
  hypothesis is `RapidDecay.hasTorusMoments`. Since
  `series c` $=f\circ$`toCircle` (`series_eq`), `torusSmooth_of_isSmooth`
  gives `TorusSmooth (series c)`.
- Coefficients: by `torusCoefficient_eq`, the coefficient of `series c` at
  $\sum_im_ib_i$ is the coefficient of $f$ at $-m$. Substituting $k\mapsto-k$
  and $\chi_{-k}=\overline{\chi_k}$ (`torusCharacter_neg`) gives
  $f(w)=\sum_kc'(-k)\overline{\chi_k(w)}$. Then `torusFourierCoeff_tsum`
  computes the coefficient at $-m$ as $c'(m)$.

`analysis` (clause 2). Let $F$ satisfy `TorusSmooth` and
$f=F\circ$`fromCircle`, which is smooth by `isSmooth_of_torusSmooth`.

- Rapid decay: by `torusCoefficient_eq` the coefficients of $F$ at
  $\sum_im_ib_i$ are $\hat f(-m)$, and $\|-m\|=\|m\|$. So
  `exists_coeff_bound` gives bounds of every order and
  `rapidlyDecreasing_of_bound` gives rapid decay.
- Inversion: `hasSum_torusFourierCoeff_mul_conj_of_isSmooth` gives
  $\sum_m\hat f(m)\overline{\chi_m(w)}=f(w)$ with $w=\texttt{toCircle}\,b\,t$.
  Re-indexing by $m\mapsto-m$ and using `torusCharacter_neg` gives
  $\sum_m\chi_m(w)\hat f(-m)=F(t)$, by `fromCircle_toCircle`. By `series_eq`
  and `torusCoefficient_eq`, the left side is
  `series (torusCoefficient σ F) t`.

## Clause 3

- `monomial_contour`: on the contour point $\nu+it$, the monomial of
  $x\in\Lambda$ is $e^{\nu(x)}\,\texttt{phase}\,x\,t$.
- `shifted_eq`: hence
  `shifted σ ν F x` $=e^{-\nu(x)}$ `torusCoefficient σ (fun t => F (contour ν t)) x`.
- `contDiff_regular_contour`: for a regular function $r$ and a family
  $e_1,\dots,e_m$ of forms, $s\mapsto r(\nu+i[\sum_is_ie_i])$ is $C^\infty$.
  The proof is by induction on `regular Λ`, the subalgebra generated by the
  monomials (`Algebra.adjoin_induction`). For a monomial the function is
  $e^{\nu(x)}\exp(i\sum_is_ie_i(x))$, which is smooth. Constants are smooth,
  and sums and products of smooth functions are smooth.
- `torusSmooth_contour`: if $F d=g$ where $d\ne0$ and $d$ does not vanish on
  the contour, then on the contour $F=g\cdot d^{-1}$. So
  $t\mapsto F(\nu+it)$ satisfies `TorusSmooth`, because inversion of a
  nowhere-vanishing smooth complex function is smooth.
- `contour_inversion`: put $h(t)=F(\nu+it)$. By `monomial_contour` and
  `shifted_eq`,
  $$\texttt{monomial}\,x\,(\nu+it)\cdot\texttt{shifted}\,\sigma\,\nu\,F\,x
    =\texttt{phase}\,x\,t\cdot\texttt{torusCoefficient}\,\sigma\,h\,x.$$
  Clause 2 applied to $h$ shows that the coefficients of $h$ are rapidly
  decreasing and that their series is $h$. Clause 1 applied to these
  coefficients gives summability. Hence the family is summable with sum
  $h(t)=F(\nu+it)$.

`fourierSeries` unpacks `FullLattice Λ` into a basis and combines
`synthesis`, `analysis` and `contour_inversion`. The Haar hypothesis
`σ.IsAddHaarMeasure` supplies the instance `σ.IsAddLeftInvariant` that these
lemmas use.
