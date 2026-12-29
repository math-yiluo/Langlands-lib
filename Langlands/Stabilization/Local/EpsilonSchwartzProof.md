# Schwartz representatives and rational spectrum for ε_M̃

`Langlands.Stabilization.Local.EpsilonSchwartz.epsilonSchwartz` proves
[`EpsilonSchwartzStatement`](EpsilonSchwartz.md). It takes two hypotheses,
`EpsilonSpectrum.CorrectionSpectrumStatement` and
`Schwartz.ClassCoefficientStatement`. The first transfers spectral properties
through a compact correction. The second identifies the coefficients of an
orbital class with those of a representative.

This is the deduction in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.4.4 (6)–(7), pp. 977–978, with the height
coefficients and Fourier series of VIII.1.7 (1), (3)–(4), pp. 950–952
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The source uses VIII.1.8
and VIII.3.6 for the two theta maps. In Lean the corresponding spectral
properties of the comparison maps are hypotheses.

## A map realizing the defect

The theorem `realized` proves `RealizedStatement`. Fix a full lattice `Λ`,
an orbital chart `O`, a family `π` of linear forms on compact orbital classes
and a map `ε` satisfying [`Epsilon.Realizes`](EpsilonMap.md). For a test `f`
in `tests00`, the fourth clause of `Realizes` gives a compact class `c f` with
\[
  \varepsilon(f)=\theta(f)+\operatorname{ofCompact}(c(f)).
\]
If `θ f.val` has `HasSpectrum` for `π`, the first clause of
[`CorrectionSpectrumStatement`](EpsilonSpectrum.md) gives `HasSpectrum` for
`ε f` both for `π` and for its complex linear span. When `θ = θE - θO`,
evaluation of the difference of linear maps gives the decomposition with
`θE f.val - θO f.val` as the first term. The second clause gives the same
conclusions from the hypotheses on the two terms separately.

Now assume `HasSpectrum O coroot π (ε f)`. The last clause of `Realizes`
gives a linear choice `F` of representatives. Take \(\varphi=F(f)\), which
is bi-invariant under a compact open subgroup. Since its class is `ε f`,
evaluation of this class at `i ∈ S` is the orbital integral of \(\varphi\).
The first clause of `Realizes` therefore gives the required regular value
\[
  O.\mathrm{almost}.\mathrm{orbital}_i(\varphi)
    = IE(O.\mathrm{compact}.\mathrm{eval}_i)(f)
      - I(O.\mathrm{compact}.\mathrm{eval}_i)(f).
\]

Write \(q_0\) for `O.compact.kernel.mkQ`. Substituting the class of
\(\varphi\) for `ε f` in the first clause of
[`ClassCoefficientStatement`](Schwartz/Coefficient.md) gives `hcoeff`, an
equality of sequences for every linear form \(T\) on compact classes. At
height \(X\) it reads
\[
  T\bigl(O.\mathrm{component}_X(\varepsilon(f))\bigr)
    =(T\circ q_0)\bigl(D.\mathrm{slice}_X(\varphi)\bigr).
\]
Every distribution in `pullback O π` has the form \(T\circ q_0\) with
\(T\in\pi\). The left side decreases rapidly in \(X\) by the first part of
`HasSpectrum`, giving `IsSchwartz` for \(\varphi\). For the rationality
clause, the second part of `HasSpectrum` supplies a coroot-rational function
for each \(T\in\pi\). Both spectral functions apply `series` to the respective
coefficient sequences. Rewriting by `hcoeff` identifies the two Fourier
series on the imaginary torus, so the same rational function works for
\(\varphi\). This uses no convergence of the series off that torus.

## The constructed map

The theorem `constructed` proves `ConstructedStatement`. It applies
`EpsilonMapStatement` with its five premises on local defects, patching,
detection, evaluation and evaluation germs. The supplied `GeometricData`
and `Away` for `θE - θO` then give `Realizes` for `Epsilon.epsilon` on
`leviChart O`. At each `f`, the difference case of `realized` yields the two
class conclusions. Its representative clause uses the conclusion for `π`
to produce the desired Schwartz representative. Finally `epsilonSchwartz`
pairs `realized` and `constructed` under the two common hypotheses.
