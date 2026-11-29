# The Kummer line at the point −1

This module trivializes the Kummer line at a point where the Kummer
function has an \(n\)-th root, and applies this to the rational point
\(-1\) of the punctured affine line over a finite field after passage
to an algebraic closure. Coefficients are in the algebraic closure
\(E\) of \(\mathbf Q_\ell\). Each statement below lists the hypotheses
of its Lean declaration.

## Pullback of a Kummer line through its cover

Let \(Y\) be a connected scheme, \(\ell\) a prime, \(n>0\) an integer
whose image in \(\Gamma(Y,\mathcal O_Y)\) is a unit, \(f\) a unit of
\(\Gamma(Y,\mathcal O_Y)\), and \(\zeta\) a global section with
\(\zeta^n=1\). Assume that there are a separably closed field
\(\Omega\) and a point \(s\colon\operatorname{Spec}\Omega\to Y\) at
which \(\zeta\) is a primitive \(n\)-th root of unity. Let \(\chi\) be
a character of \(\mathbf Z/n\) with values in \(E\), and let
\(\mathcal K_\chi(f)\) be the Kummer line `condensedKummerLine`, the
\(\chi\)-isotypic summand of the pushforward of the unit from the
cover \(\pi_f\colon Y[f^{1/n}]\to Y\) of \(n\)-th roots of \(f\).

For every scheme \(X\) and every morphism \(t\colon X\to Y[f^{1/n}]\),
`condensedKummerLinePullbackIso` is an isomorphism of modules over the
condensed coefficient ring of \(X\)
\[
  (\pi_f\circ t)^*\,\mathcal K_\chi(f)\;\simeq\;\text{the regular module}.
\]
For the proof, the morphism from \(\pi_f^*\mathcal K_\chi(f)\) to the
unit of the cover that is adjoint to the inclusion of the summand is an
isomorphism (`isIso_character_coverAdjoint_over`; this uses that the
cover is split at \(s\) with group \(\mathbf Z/n\) and that \(n\) is
invertible in \(E\)). Pullback along \(t\) of this isomorphism, with
the compatibility of pullback with composition and the fact that
pullback preserves the regular module, gives the result. The
isomorphism is the one determined by these choices; no root of unity
is chosen beyond \(\zeta\).

## The point −1 of the punctured line

`isPullback_id_of_mono` is the categorical fact that, in any category,
for a morphism \(a\colon X\to Y\) and a monomorphism
\(i\colon Y\to Z\), the square with sides \(a\), \(\mathrm{id}_X\),
\(i\) and \(i\circ a\) is a pullback.

Let \(k\) be a field, \(A\) the affine line over \(k\), \(j\) the
inclusion of the punctured line (the locus where the coordinate is
invertible), and \(i_{-1}\colon\operatorname{Spec}k\to A\) the
rational point \(-1\) (`fourierNegativeOnePoint`). Since \(-1\) is a
unit of \(k\), the point factors through the punctured line:
`fourierNegativeOnePuncturedPoint` is the morphism
\(i'_{-1}\colon\operatorname{Spec}k\to A\smallsetminus\{0\}\) over
\(k\), `fourierNegativeOnePuncturedPoint_comp` states
\(j\circ i'_{-1}=i_{-1}\), and
`fourierNegativeOnePuncturedPoint_appTop_coord` states that
\(i'_{-1}\) sends the coordinate of the punctured line to \(-1\).

Assume now that \(k\) is finite and that \(\ell\) is a prime different
from the characteristic of \(k\). For every bounded constructible
complex \(K\) on the punctured line over \(k\),
`boundedConstructibleNegativeOnePointIso` is an isomorphism on
\(\operatorname{Spec}k\)
\[
  i_{-1}^*\,j_!K\;\simeq\;{i'_{-1}}^{*}K .
\]
It is base change for compact pushforward along the pullback square of
`isPullback_id_of_mono` for \(a=i'_{-1}\) and the monomorphism \(j\),
followed by the identification of compact pushforward along the
identity with the identity functor.

## The geometric fibre of the Kummer line at −1

Keep \(k\) finite and \(\ell\) different from its characteristic. Let
\(n>0\) be an integer with a chosen primitive \(n\)-th root of unity
\(\zeta_0\) in \(k\), let \(\chi\) be a character of \(\mathbf Z/n\)
with values in \(E\) (the trivial character is allowed), and let
\(\mathcal K_\chi\) be the Kummer line of the coordinate on the
punctured line (`kummerLine`, and `boundedConstructibleKummerLine` as
a bounded constructible complex). Let \(\bar k\) be the algebraic
closure of \(k\) and \(\pi\colon\operatorname{Spec}\bar k\to
\operatorname{Spec}k\) the corresponding morphism.

Let \(z\in\bar k\) satisfy \(z^n=-1\). Then the geometric point
\(i'_{-1}\circ\pi\) lifts to the Kummer cover of the coordinate by the
root \(z\), and `condensedKummerLinePullbackIso` gives
`kummerLineGeometricNegativeOneIso`: an isomorphism between
\((i'_{-1}\circ\pi)^*\mathcal K_\chi\) and the regular module on
\(\operatorname{Spec}\bar k\). Its hypotheses hold because \(n\) is
invertible in \(k\), the coordinate is a unit on the punctured line,
and \(\zeta_0\) is primitive at the geometric point \(1\).

With the same data, `geometricKummerNegativeOnePointIso` is an
isomorphism in the derived category of modules over the condensed
coefficient ring of \(\operatorname{Spec}\bar k\)
\[
  L\pi^*\bigl(i_{-1}^*\,j_!\mathcal K_\chi\bigr)\;\simeq\;\mathbf 1 ,
\]
where \(\mathbf 1\) is the monoidal unit. It is the composite of
`boundedConstructibleNegativeOnePointIso`, the compatibility of the
bounded constructible pullback with the derived pullback, the
compatibility of derived pullbacks with composition, the fact that the
derived pullback of a module in degree zero along
\(i'_{-1}\circ\pi\) is its pullback in degree zero,
`kummerLineGeometricNegativeOneIso`, and the identification of the
regular module in degree zero with the unit. The isomorphism depends
on the root \(z\).

Since \(\bar k\) is algebraically closed and \(n>0\), a root \(z\) of
\(z^n=-1\) exists; `nonempty_geometricKummerNegativeOnePointIso`
states, under the hypotheses of this section without the choice of
\(z\), that \(L\pi^*(i_{-1}^*\,j_!\mathcal K_\chi)\) is isomorphic to
the unit.

## Origin

The Kummer sheaves are those of Laumon 1987, Remarque (1.1.3.7),
p. 140, defined through the cover of \(n\)-th roots. That source does
not state the trivialization at a point; it is the direct consequence
of the definition proved here: the Kummer line becomes trivial on its
own cover, hence at every point that lifts to the cover. The module
uses it at the geometric point above \(-1\). The fibre at \(-1\) over
\(k\) itself, before passage to \(\bar k\), need not be isomorphic
to the unit: Frobenius acts on it by a scalar, which this module does
not compute.
