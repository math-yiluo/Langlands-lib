# Traces of the Harris similitude group in analytic families of tempered traces

`HarrisAnalyticTraceExpansionStatement D C` states the representation-theoretic
part of the argument by which tempered traces determine all traces on the real
points \(G\) of the Harris similitude group. The file states the proposition and
does not prove it. The module
`Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction` proves that it
implies `HarrisTemperedTraceDeterminationStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`.

## Statement

Notation is that of `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`:
\(\sigma\) is the rational involution of `D`, \(G\) its real points, \(G_1\) the
norm-one subgroup, and `RealRepresentation D C` the irreducible admissible
Hilbert realizations, with the trace `HasTrace` of the integrated operator on
\(G_1\) and the tempered condition `IsTempered`. An element \(f\) of
`TestFunction σ χ` is a smooth function on \(G\) whose restriction to \(G_1\) has
compact support and which is covariant by \(\chi\) under the positive real
scalars: \(f(r\cdot g)=\chi(r)f(g)\) for \(r>0\). The separate predicate
`IsCentrallyCovariant D f` imposes covariance by \(\chi\) under the whole real
centre \(Z(\mathbb R)\): \(f(zg)=\chi(z)f(g)\) for \(z\in Z(\mathbb R)\).

The proposition asserts, for every character \(\chi\) of \(Z(\mathbb R)\), every
Haar measure \(\mu\) on \(G_1\) and every representation \(P\) with central
character \(\chi^{-1}\) (`HasCentralCharacter σ P.linearAction χ⁻¹`), that there
are \(m\in\mathbb N\), dimensions \(k_j\), integers \(a_j\), functions
\[
 t_j:\ \texttt{TestFunction}\ \sigma\ \chi\to(\mathbb C^{k_j}\to\mathbb C)
\]
and parameters \(\nu_j\in\mathbb C^{k_j}\) (\(j<m\)) such that, for centrally
covariant test functions \(f\) (`IsCentrallyCovariant D f`):

1. every trace \(c\) of \(f\) on \(P\) equals \(\sum_j a_j\,t_j(f)(\nu_j)\);
2. each \(t_j(f)\) is entire on \(\mathbb C^{k_j}\) (`Differentiable ℂ`);
3. for every \(j\) and every \(y\in\mathbb R^{k_j}\) there are finitely many
   representations \(Q_1,\dots,Q_r\), each with central character \(\chi^{-1}\)
   and tempered, such that every centrally covariant \(f\) has traces \(b_i\) on
   the \(Q_i\) with \(t_j(f)(iy)=\sum_i b_i\). The imaginary point \(iy\) is
   `fun l => Complex.I * (y l : ℂ)`.

The functions \(t_j\) are bare functions of the test function and the parameter:
the proposition introduces no second notion of representation or trace. The
representations \(Q_i\) and their number may depend on \(j\) and \(y\) but not on
\(f\).

## Mathematical origin

In the sources \(t_j(f)(\nu')\) is the trace of \(f\) on the basic representation
\(\pi_{\delta_j,\nu_\chi+\nu'}\), the representation induced from a cuspidal
parabolic subgroup with Levi component \(M={}^0\!M\,A\), from an irreducible
unitary representation \(\delta_j\) of \({}^0\!M\) (a discrete series or a
nondegenerate limit of discrete series) and the parameter
\(\nu_\chi+\nu'\in\mathfrak a^*_{\mathbb C}\). Here \(\nu_\chi\) is the exponent of
\(\chi^{-1}\) on the split centre \(A_G^+\), and \(\nu'\) runs over the complex
linear forms on \(\mathfrak a\) that vanish on \(\mathfrak a_G\), a space of
complex dimension \(k_j=\dim\mathfrak a-\dim\mathfrak a_G\), identified with
\(\mathbb C^{k_j}\) by a real basis, so that its imaginary points are the
\(iy\) with \(y\in\mathbb R^{k_j}\).

- Part 1 is the theorem of Harish-Chandra and Zuckerman: the Grothendieck group of
  Harish-Chandra modules of finite length is generated over \(\mathbb Z\) by the
  basic representations, and those occurring in the expansion of an irreducible
  \(\pi\) have the infinitesimal character of \(\pi\) (Clozel–Delorme 1990, §5.2).
  Projection to the block of the compact central character
  \(\chi^{-1}|_{Z_1}\), where \(Z_1=Z(\mathbb R)\cap G_1\), and the infinitesimal
  character restricted to \(\mathfrak a_G\) leave an expansion in basic
  representations with central character \(\chi^{-1}\), whose parameters have
  the form \(\nu_\chi+\nu'\). Kottwitz (1992, printed p. 657) uses the expansion
  in standard characters for the representations in \(\Pi_\infty\), at their
  regular infinitesimal character, to show that the traces of pseudo-coefficients
  on them are integers.
- Part 2 is the holomorphy of the traces of induced representations in the
  inducing parameter, through which Clozel–Delorme (1990, §5.1) formulate the
  invariant Paley–Wiener theorem.
- Part 3: for imaginary \(\nu'\) the restriction of \(\pi_{\delta,\nu_\chi+\nu'}\)
  to \(G_1\) is unitary and tempered, so it is a finite direct sum of irreducible
  tempered representations, each with central character \(\chi^{-1}\), and the
  trace of the induced representation is the sum of their traces.

The Markdown page of `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`, in
its section on tempered traces, works out the central characters of the basic
representations and the passage to the block of \(\chi^{-1}|_{Z_1}\) in detail.
The sources state these results for Harish-Chandra modules, for \(K\)-finite
compactly supported functions and, in §5.2, for a group with compact centre; the
proposition asserts them for the smooth functions `TestFunction σ χ`, the Hilbert
realizations `RealRepresentation D C` and the trace `HasTrace` of the integrated
operator on \(G_1\). This passage is part of what it asserts.

## Sources

- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. Introduction, printed
  p. 194 (basic representations); §1.3, printed p. 198 (cuspidal parabolic
  subgroups and induced representations); §5.1, printed pp. 211–212; §5.2 with the
  theorem of Harish-Chandra and Zuckerman, printed p. 212.
  [Original article](https://doi.org/10.24033/asens.1602)
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657 (PDF p. 5): the
  expansion in standard characters of the representations in \(\Pi_\infty\).
  [Original article](https://doi.org/10.1007/BF02100620)
