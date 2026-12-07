# Approximating shifted profiles by finite sums of separated profiles

Let \(h_0 : \mathbb R^m \to \mathbb C\) be smooth with compact support, let
\(C \ge 0\) and \(\varepsilon > 0\). `ProfilePartitionApproximationStatement`
states that there are a finite set \(s\) of points of \(\mathbb R^m\) and smooth
compactly supported real functions \(\chi_y\) (\(y \in s\)) such that
\[
  \Bigl| h_0(x + c) - \sum_{y \in s} \chi_y(x)\, h_0(y + c) \Bigr|
  \le \varepsilon \cdot \mathbf 1_{K_0}(x)
  \qquad (x \in \mathbb R^m,\ \|c\| \le C),
\]
where \(K_0 = \operatorname{tsupport} h_0 + \overline B(0, C + 1)\) is a compact
set that depends only on \(h_0\) and \(C\). Thus a function of \(x\) and of a
bounded shift \(c\) is approximated uniformly by finite sums of products of a
function of \(x\) and a function of \(c\), with the error supported in a fixed
compact set of \(x\). `profilePartitionApproximation` proves it.

## Proof

Let \(L\) be a Lipschitz constant of \(h_0\)
(`ContDiff.lipschitzWith_of_hasCompactSupport`) and
\(\delta = \min(1, \varepsilon/(L+1))\). The set
\(E_1 = \operatorname{tsupport} h_0 + \overline B(0, C)\) is compact, so it is
covered by finitely many balls \(B(y, \delta)\) with \(y \in s \subseteq E_1\).
A smooth partition of unity on \(E_1\) subordinate to these balls
(`SmoothPartitionOfUnity.exists_isSubordinate`) gives the \(\chi_y\): they are
nonnegative, their sum is at most \(1\) everywhere and equal to \(1\) on
\(E_1\), and \(\chi_y(x) \neq 0\) implies \(|x - y| < \delta\).

For \(\|c\| \le C\) the term \((1 - \sum_y \chi_y(x))\, h_0(x + c)\) vanishes.
Either \(x \in E_1\) and the sum is \(1\), or \(x \notin E_1\) and then
\(x + c \notin \operatorname{tsupport} h_0\). Hence the error is
\(\sum_y \chi_y(x)\,(h_0(x+c) - h_0(y+c))\), of absolute value at most
\(\sum_y \chi_y(x)\, L\delta \le L\delta \le \varepsilon\). If the error is
nonzero, some \(\chi_y(x) \neq 0\) with \(y \in E_1\) and
\(|x - y| < \delta \le 1\), so \(x \in K_0\).

The intended use takes \(x\) to be the projected height of a point and \(c\)
the bounded increment of the projected height under a fixed right
translation. Each product \(\chi_y(x)\, h_0(y + c)\) then separates into a
height profile and a smooth function of the increment.
