# Proof of the spectral properties of the map ε_M̃

`Langlands.Stabilization.Local.EpsilonSpectrum.epsilonSpectrum` proves
[`EpsilonSpectrumStatement`](EpsilonSpectrum.md). This is the deduction of (6) and (7)
at the end of the proof of the proposition in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.4.4, printed pp. 977–978 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`). In the source, (6) and (7) for
\(\epsilon_{\tilde M}(f)\) follow from VIII.1.8 and VIII.3.6 once
\(\epsilon_{\tilde M}(f)\) is written as a combination of the compact theta maps plus a
compactly supported function. The Lean proof does the same in two steps. First it
treats the compactly supported summand by hand. Then it closes the sum under the
linearity premise.

The statement has two premises, `EndoscopicSpectrum.LinearStatement` (`hL`) and
`Schwartz.ClassCoefficientStatement` (`hCC`). The proof uses only their second clauses.

## The compact clause

`compactSpectrum` derives `CompactSpectrumStatement` from `hCC` alone. Fix an orbital
chart `O` with heights in `Λ` and a compact class `c`. The second clause of `hCC` gives
two facts about `O.ofCompact c`:

* the set \(S\) of heights \(X\) with `O.component X (O.ofCompact c) ≠ 0` is finite;
* `O.ofCompact c` satisfies `IsSchwartzClass O π` for every family `π`.

Fix a linear form `T` and write \(a_X\) for `classCoefficient O T (O.ofCompact c) X`,
that is \(T\) applied to the component at height \(X\). Then \(a_X=0\) for
\(X\notin S\). The spectral function is the series
\(\sum'_{X} \mathrm{phase}_X(t)\,a_X\) (`Schwartz.series`). Since its terms vanish off the
finite set \(S\), `tsum_eq_sum` makes it the finite sum over \(S\).

The auxiliary lemma `phase_eq_monomial` identifies the Fourier character with a lattice
monomial on the imaginary torus. It reads
\(\mathrm{phase}_X(t)=\mathrm{monomial}_X(\mathrm{contour}_0(t))\). Both sides unfold to
\(\exp(i\,\mu(X))\), where \(\mu\) is the chosen representative `t.out` of the point
\(t\) of the real torus. Therefore the
spectral function equals `imaginaryRestriction g` for
\[
  g=\sum_{X\in S} a_X\,\mathrm{monomial}_X .
\]
Each monomial is one of the generators of the algebra `regular Λ`
(`Algebra.subset_adjoin`). Closure under scalar multiples and finite sums puts \(g\) in
`regular Λ`. This proves the first conjunct.

For the second conjunct, take a family `π`. The Schwartz half of `HasSpectrum` is the
second fact above. For the rationality half, take \(T\in\pi\) and the regular \(g\)
just constructed. The function \(g\) is coroot-rational (`IsCorootRational`) with the
empty list of denominators. The condition `OnCorootRays` on the empty list holds
vacuously. Since `denominator []` is the empty product \(1\), the identity
\(g(z)\cdot 1=g(z)\) is the required clearing of denominators, with \(g\) itself as
the regular numerator. So `HasRationalSpectrum O coroot T (O.ofCompact c)` holds with
witness \(g\).

## The correction clause

`epsilonSpectrum` first applies `compactSpectrum` to `hCC`. For the correction clause,
fix a full lattice `Λ`, coroot rays `coroot`, an orbital chart `O` and a family `π`.
The second clause of `hL` gives a submodule `U` of `O.almost.Q` with
\(q\in U\) if and only if `HasSpectrum O coroot π q`. It also gives the implication
from `HasSpectrum` for `π` to `HasSpectrum` for `Submodule.span ℂ π`.

By the compact clause every `O.ofCompact c` satisfies `HasSpectrum` for `π`, so it
lies in `U`. In the first case \(e=a+\mathrm{ofCompact}(c)\) with \(a\in U\). In the
second case \(e=a-b+\mathrm{ofCompact}(c)\) with \(a,b\in U\). In both cases `add_mem`
and `sub_mem` give \(e\in U\), hence `HasSpectrum O coroot π e`. The span implication
then gives `HasSpectrum O coroot (Submodule.span ℂ π) e`.

The proof depends only on `propext`, `Classical.choice` and `Quot.sound`.
