# Poles and residues of the function Γ₁ (MW IX.5.4, IX.5.15)

The module `Langlands.Stabilization.Local.Archimedean.GammaOne` states the analytic properties of
the function \(\Gamma_1\) of Mœglin–Waldspurger that their chapter IX uses: it is even, it is
holomorphic off the nonzero integers, it has the value \(\log 2\) at \(0\), and its residue at a
nonzero integer \(k\) is \(p(k)=(-1)^k\operatorname{sgn}(k)/2\).

## The source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2 (2016), source
`moeglin-waldspurger-2016-twisted-stabilization-2`.

* IX.5.4, printed p. 1070. MW define, for a complex variable \(s\),
  \[
  \Gamma_1(s)=\frac14\Big(\frac{\Gamma'(s/2)}{\Gamma(s/2)}+\frac{\Gamma'(-s/2)}{\Gamma(-s/2)}
  -\frac{\Gamma'((1+s)/2)}{\Gamma((1+s)/2)}-\frac{\Gamma'((1-s)/2)}{\Gamma((1-s)/2)}\Big),
  \]
  and use the parity of \(\Gamma_1\) to see that their formula (4) does not change when a coroot
  \(\check\alpha_i\) is replaced by \(-\check\alpha_i\). On the same page they state the classical
  series \(\Gamma_1(s)=\sum_{k\geq1}(-1)^k k/(s^2-k^2)\).
* IX.5.15, printed p. 1086, proof of the proposition. MW define \(p:\mathbb C\to\{-1/2,0,1/2\}\)
  by \(p(k)=(-1)^k\operatorname{sgn}(k)/2\) for \(k\in\mathbb Z\smallsetminus\{0\}\) and \(p(s)=0\) for
  \(s\notin\mathbb Z\) or \(s=0\). They note that the poles of \(\Gamma_1\) are the points \(s\) with
  \(p(s)\neq0\), and that the residue of \(\Gamma_1\) at such a point is \(p(s)\).

As a meromorphic function, \(\Gamma_1\) has a removable singularity at \(0\): the poles of
\(\psi(s/2)\) and \(\psi(-s/2)\) at \(0\) cancel. Here \(\psi=\Gamma'/\Gamma\).

## The module

The module imports `Langlands.Stabilization.Local.Archimedean.RhoFamily`, which defines
`gammaOne s` as the four-term expression above, written with Mathlib's `Complex.digamma`
(\(\psi\)).

Mathlib's `Complex.digamma` is `logDeriv Gamma`, that is `deriv Gamma / Gamma`. At a pole of
\(\Gamma\) (a nonpositive integer) Mathlib's `Gamma` takes the value `0`, so `digamma` takes the
value `0` there. So `gammaOne` is the function
\(\Gamma_1\) only away from the even integers. At \(0\) it is not the value of the holomorphic
function \(\Gamma_1\), and at the nonzero even integers, which are poles, it takes some finite
value. For this reason the module defines a second expression.

* `gammaOneReg s` is
  \[
  \tfrac14\big(\psi(1+s/2)+\psi(1-s/2)-\psi((1+s)/2)-\psi((1-s)/2)\big).
  \]
  The recurrence \(\psi(z+1)=\psi(z)+z^{-1}\) gives \(\psi(1+s/2)+\psi(1-s/2)=\psi(s/2)+\psi(-s/2)\) when
  \(s/2\) is not an integer, because the two terms \((s/2)^{-1}\) and \((-s/2)^{-1}\) cancel. So
  `gammaOneReg` is the holomorphic function \(\Gamma_1\), including at \(0\).
* `gammaOneResidue k` is `(-1) ^ k.natAbs * k.sign / 2`, MW's \(p(k)\) for an integer \(k\). It is
  `0` at \(k=0\), as \(p(0)=0\) in MW.

`GammaOneStatement` is the conjunction of five statements.

1. *Parity.* `gammaOne (-s) = gammaOne s` for every complex `s`.
2. *Regularization.* If `s` is not of the form `2 * k` with `k : ℤ`, then
   `gammaOne s = gammaOneReg s`.
3. *Holomorphy.* `gammaOneReg` is analytic (`AnalyticOnNhd ℂ`) on the set of complex numbers that
   are not nonzero integers.
4. *Value at 0.* `gammaOneReg 0 = Complex.log 2`. By the definition this is
   \(\tfrac14(2\psi(1)-2\psi(1/2))\), and \(\psi(1)=-\gamma\), \(\psi(1/2)=-\gamma-2\log2\).
5. *Residues.* For every nonzero integer `k`, `(s - k) * gammaOne s` tends to
   `gammaOneResidue k` as `s` tends to `k` with `s ≠ k` (the filter `𝓝[≠] k`). This is MW's
   statement that the residue of \(\Gamma_1\) at \(k\) is \(p(k)\). The function `gammaOne` may be used
   here because it agrees with \(\Gamma_1\) on a punctured neighbourhood of `k` (statement 2: the
   other even integers are at distance at least \(1\)).

By statements 2 and 3, \(\Gamma_1\) is holomorphic on the punctured disc of radius \(1\) around a
nonzero integer \(k\). There statement 5 is equivalent to \(\Gamma_1\) having a simple pole at \(k\)
with residue \(p(k)\), because \(p(k)\neq0\). With statement 3 this is MW's description of the poles
as the points where \(p\neq0\), with residue \(p\).

The residues come from the four digamma terms. At \(k=2n\) with \(n\geq1\), only \(\psi(-s/2)\) has a
pole. Its residue in the variable \(s\) is \(2\), since \(\psi\) has residue \(-1\) at each
nonpositive integer. This gives \(2/4=1/2=p(2n)\). At \(k=2n+1\) with \(n\geq0\), only
\(\psi((1-s)/2)\) has a pole, entering with the sign \(-\). This gives \(-1/2=p(2n+1)\). Negative
\(k\) follow by parity, which changes the sign of the residue.

## Scope

The module states these properties and does not prove them. It does not contain the series
\(\Gamma_1(s)=\sum_{k\geq1}(-1)^k k/(s^2-k^2)\) of IX.5.4, MW's bounds (5) of IX.5.4, the property (2)
of \(p\) in IX.5.15, or the proposition of IX.5.15.
