# Tempered traces determine traces, from the analytic expansion of traces

`harrisTemperedTraceDeterminationReduction` proves
`HarrisTemperedTraceDeterminationReductionStatement D C`: the expansion of traces in
entire families of traces that are sums of tempered traces at imaginary parameters,
`HarrisAnalyticTraceExpansionStatement D C` of
`Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement`, implies
`HarrisTemperedTraceDeterminationStatement D C` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`. That is, if a centrally
covariant test function \(f\in\) `TestFunction σ χ` has trace \(0\) on every
tempered representation with central character \(\chi^{-1}\), then every trace of
\(f\) on every representation with central character \(\chi^{-1}\) is \(0\).

The proof is unconditional given the premise; the premise is stated, with its
sources, in its own module, which does not prove it.

## Auxiliary result

`eq_zero_of_differentiable_of_imaginary`: an entire function \(T\) on
\(\mathbb C^k\) that vanishes at every purely imaginary point \(iy\),
\(y\in\mathbb R^k\), vanishes everywhere. The purely imaginary points are the
points `realSlice 0 y` of the slice through \(0\) parallel to \(i\mathbb R^k\)
(`realSlice_apply`). Given \(z\in\mathbb C^k\), the identity theorem on a totally
real slice, `eqOn_zero_of_realSlice` of
`Langlands.Analysis.SeveralComplex.RealSliceIdentity`, applied on the ball of
radius \(\|z\|+1\) about \(0\) with \(\delta=1\), shows \(T(z)=0\).

## Proof

Fix \(\chi\), a Haar measure \(\mu\) on \(G_1\), a centrally covariant \(f\) whose
traces on the tempered representations with central character \(\chi^{-1}\) are
\(0\), a representation \(P\) with central character \(\chi^{-1}\) and a trace
\(c\) of \(f\) on \(P\). The premise applied to \(\chi\), \(\mu\) and \(P\) gives
integers \(a_j\), families \(t_j\) and parameters \(\nu_j\) with
\(c=\sum_ja_j\,t_j(f)(\nu_j)\), so it suffices that every \(t_j(f)\) vanishes.

For \(y\in\mathbb R^{k_j}\) the premise gives tempered representations
\(Q_1,\dots,Q_r\) with central character \(\chi^{-1}\) and traces \(b_i\) of \(f\)
on the \(Q_i\) with \(t_j(f)(iy)=\sum_ib_i\). By hypothesis \(f\) has trace \(0\)
on each \(Q_i\), and a trace is unique (`RealRepresentation.hasTrace_unique` of
`Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace`), so every \(b_i=0\) and
\(t_j(f)(iy)=0\). Since \(t_j(f)\) is entire,
`eq_zero_of_differentiable_of_imaginary` gives \(t_j(f)(\nu_j)=0\). Hence
\(c=0\).

## Sources

The premise rests on two sources. L. Clozel and P. Delorme, *Le théorème de
Paley-Wiener invariant pour les groupes de Lie réductifs. II*, Ann. Sci. École
Norm. Sup. (4) 23 (1990), 193–228, provide the traces of the induced basic
representations as holomorphic functions of the inducing parameter (§5.1, printed
pp. 211–212) and recall that the basic representations generate the Grothendieck
group of Harish-Chandra modules of finite length over \(\mathbb Z\) (§5.2, printed
p. 212). R. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, printed p. 657, applies the
expansion in standard characters, at the regular infinitesimal character of the
representations in \(\Pi_\infty\), to show that the traces of pseudo-coefficients
are integers. The continuation from imaginary parameters is the deduction of this
module, not a step quoted from these passages: the Lean proof applies
the identity theorem on the imaginary slice to the fixed-central-character families
of the premise. The Markdown page of
`Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement` describes the
representation-theoretic content of the premise and its sources in detail.
[Clozel–Delorme](https://doi.org/10.24033/asens.1602),
[Kottwitz](https://doi.org/10.1007/BF02100620)
