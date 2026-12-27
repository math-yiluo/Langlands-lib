# Central translation of multiplier iterates

`CentralIterates.Statement` relates the proper cancellation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.11, p. 1219, to the Fourier argument in X.7.2, p. 1230,
(1)–(3). The heights follow X.5.1, p. 1206. The operator law records the
ambient multiplier action used in X.7.1, pp. 1227–1228, and X.7.2.

Assume the central comparison, modulation and transfer statements with
their indicated character, discrete and induction inputs. Use the
realization, exhaustion and matching hypotheses in the Lean statement,
including compatibility of transfer with the lifted centre. Suppose the
initial family $g(p)$ consists of height modulations of $g(0)$. The tests
$a_n(p)$ start at $g(p)$ and realize successive applications of one
multiplier on the ambient representations. Each has the prescribed unit
outside the finite set. No modulation law for $a_n$ with $n>0$ is needed.

For each height $X$, the translated family is

$$b_n(p)(y)=\mathbf e(\langle p,X\rangle)\,a_n(p)(y\,\mathrm{lift}(X)).$$

Its initial member is the height modulation of the translate of $g(0)$.
It realizes the same multiplier action and preserves the outside unit.
There exist matching tests for every iterate.

For any such matches, assume the specified finite and infinite rows,
induction hypotheses and proper comparisons on the expansions at each
frequency. The full difference `CentralComparison.difference` on the
translated tests then equals the original discrete difference times the
phase. If the latter discrete difference is integrable, the full
translated difference is integrable and its integral is the inverse
Fourier transform at $X$. This identifies the ambient side of the
comparison. The relation to the Levi epsilon test is a further input.
