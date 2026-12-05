# Integral traces off the tempered spectrum from the basic trace expansion

The module `Langlands.Shimura.PEL.HarrisIntegralTraceExtensionReduction` derives
`HarrisIntegralTraceExtensionStatement` of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs` from
`HarrisBasicTraceExpansionStatement` of
`Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`, the expansion of
irreducible traces in tempered traces and in traces of basic representations
induced from proper cuspidal parabolic subgroups. Along the way it proves an
identity theorem for entire functions on \(\mathbb C^d\) that vanish at almost
all imaginary points.

## Statement

`HarrisIntegralTraceExtensionReductionStatement D C ρ`, for a
finite-dimensional coefficient `ρ`, is the implication
\[
\texttt{HarrisBasicTraceExpansionStatement}\ D\ C\ \rho
\ \to\ \texttt{HarrisIntegralTraceExtensionStatement}\ D\ C\ \rho .
\]
All five universe levels `u v w a h` are free, and the representations in both
propositions live in the same universe `h`. The conclusion says: for `ρ`
irreducible after extension to \(\mathbb C\), a character \(\chi\) of the centre of
\(G\) that is the central character of the coefficient, a Haar measure \(\mu\) on
\(G_1\) and a `K_∞`-finite `TestFunction σ χ` \(f\), if `HasIntegralDualTraces`
holds for \(f\) on every tempered representation with central character
\(\chi^{-1}\), then it holds on every representation in `RealRepresentation D C`
with central character \(\chi^{-1}\). `HasIntegralDualTraces` says that the trace
of \(f\) is \(0\) on a representation without the infinitesimal character of the
contragredient coefficient and an integer on one with it.

## Identity theorem on imaginary points

- `eq_zero_of_differentiable_of_imaginaryAxis`: an entire function
  \(g:\mathbb C\to\mathbb C\) with \(g(si)=0\) for every real \(s\) outside a finite
  set \(T\) is identically zero. The points \(si\) with \(s\in(0,r)\setminus T\) lie in
  every punctured neighbourhood of \(0\), because \((0,r)\) is infinite
  (`Set.Ioo_infinite`). So the zeros accumulate at \(0\), and the identity theorem
  for analytic functions on the connected set \(\mathbb C\)
  (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`) applies.
- `eq_zero_on_line_of_differentiable_of_imaginary`: let \(F\) be entire on
  \(\mathbb C^d\), vanishing at \(it\) for every \(t\in\mathbb R^d\) outside a set
  \(S\). For \(y,e\in\mathbb R^d\) such that \(y+se\in S\) for only finitely many
  real \(s\), \(F\) vanishes on the complex line \(w\mapsto iy+we\). Apply the
  previous lemma to \(w\mapsto F(iy+we)\): at \(w=si\) the point is \(i(y+se)\).
- `eq_zero_of_differentiable_of_imaginary_off_finite`: an entire function \(F\) on
  \(\mathbb C^d\), \(d>0\), vanishing at \(it\) for every \(t\in\mathbb R^d\) outside a
  finite set \(S\) is identically zero. First, for \(t\in\mathbb R^d\) let \(e\) be
  the first coordinate vector. The map \(s\mapsto t+se\) is injective, so the
  preimage of \(S\) is finite (`Set.Finite.preimage`), and the previous lemma at
  \(w=0\) gives \(F(it)=0\). So \(F\) vanishes at every imaginary point. Second,
  write \(z\in\mathbb C^d\) as \(i\operatorname{Im}z+1\cdot\operatorname{Re}z\) and
  apply the previous lemma with \(S=\emptyset\), \(y=\operatorname{Im}z\),
  \(e=\operatorname{Re}z\) and \(w=1\).

For \(d=0\) the last statement is false (take \(S\) the single point of
\(\mathbb R^0\) and \(F=1\)), which is why `BasicTraceFamily` records `dim_pos`,
the properness of the parabolic subgroup.

## Basic traces vanish

`BasicTraceFamily.trace_eq_zero`: let `B` be a basic trace family and \(f\) a
`K_∞`-finite test function. If for all \(t\in\mathbb R^d\) outside a finite set
\(S\) every constituent of `B` at \(it\) has trace \(0\) for \(f\), then
`B.trace f ν = 0` for every parameter \(\nu\in\mathbb C^d\). By `trace_imaginary`
with all \(c_k=0\), the entire function `B.trace f` (`differentiable_trace`)
vanishes at \(it\) for \(t\notin S\); `eq_zero_of_differentiable_of_imaginary_off_finite`
concludes.

## Proof of the reduction

`harrisIntegralTraceExtensionReduction` proves the statement. Let \(f\) satisfy
the hypothesis on tempered representations and let \(P\) have central character
\(\chi^{-1}\). The expansion gives tempered \(Q_i\) with integers \(a_i\) and basic
trace families \(B_j\) with parameters \(\nu_j\) and integers \(b_j\).

1. *Basic terms.* For each \(j\), let \(S_j\) be the finite set of
   \(t\in\mathbb R^d\) such that some constituent of \(B_j\) at \(it\) has the
   infinitesimal character of the contragredient coefficient (item 2 of the
   expansion). For \(t\notin S_j\) every constituent at \(it\) is tempered with
   central character \(\chi^{-1}\) and lacks that infinitesimal character, so
   the hypothesis gives it trace \(0\). By `BasicTraceFamily.trace_eq_zero`,
   `(B j).trace f (ν j) = 0`.
2. *\(P\) without the dual infinitesimal character.* Then no \(Q_i\) has it, so
   each \(Q_i\) has trace \(0\) by the hypothesis. The expansion with all
   \(c_i=0\) gives \(P\) the trace \(0\).
3. *\(P\) with the dual infinitesimal character.* Then every \(Q_i\) has it, so
   the hypothesis gives integers \(z_i\) with \(Q_i\) of trace \(z_i\). The
   expansion with \(c_i=z_i\) gives \(P\) the trace \(\sum_i a_iz_i\), an integer.

In both cases the trace-class property of the operator of \(f\) on \(P\) comes
with the trace from the expansion. The hypothesis that \(\chi\) is the central
character of the coefficient is not used.

## Sources

- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. §5.2, printed
  p. 212: the theorem of Harish-Chandra and Zuckerman; Théorème 1, printed
  p. 195: holomorphy of the traces of basic representations. The argument above
  is the one sketched on the Markdown page of `HarrisPseudoCoefficientInputs`.
  [Original article](https://doi.org/10.24033/asens.1602)
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657: the deduction of
  integral traces on \(\Pi_\infty\) for the chosen pseudo-coefficient.
  [Original article](https://doi.org/10.1007/BF02100620)
