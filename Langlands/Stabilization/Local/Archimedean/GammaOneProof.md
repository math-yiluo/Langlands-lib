# The regular value and residues of Γ₁

`Langlands.Stabilization.Local.Archimedean.gammaOne_spec` proves all five
clauses of [`GammaOneStatement`](GammaOne.md). Mœglin–Waldspurger define
\(\Gamma_1\) and use its parity in *Stabilisation de la formule des traces
tordue*, vol. 2, IX.5.4, p. 1070. The proof of the proposition in IX.5.15,
p. 1086, gives the poles and their residues \(p(k)\). The argument here
uses the reciprocal Gamma function and requires no series expansion.

## The logarithmic derivative

Write \(G(z)=1/\Gamma(z)\). By `Complex.differentiable_one_div_Gamma`,
\(G\) is entire. Applying `logDeriv_fun_zpow` to \(G\) with exponent
\(-1\) gives
\[
  \psi=\operatorname{logDeriv}\Gamma=-\operatorname{logDeriv}G.
\]
This identity holds even at the nonpositive integers under Lean's
convention for division by zero. Away from those integers \(G\ne0\), so
`analyticAt_digamma` obtains analyticity from the quotient \(-G'/G\).

The zeros of \(G\) at \(-n\), \(n\ge0\), are simple. Indeed,
`deriv_invGamma_ne_zero` differentiates \(G(z)=zG(z+1)\) to get
\[
  G'(z)=G(z+1)+zG'(z+1).
\]
At zero this gives \(G'(0)=G(1)=1\). At \(-n-1\) the first term
vanishes, so \(G'(-n-1)=(-n-1)G'(-n)\ne0\) by induction.
`AnalyticAt.tendsto_mul_logDeriv_simple_zero` now gives a limit of one
for \((z+n)\operatorname{logDeriv}G(z)\) as \(z\to -n\) through the
punctured neighbourhood. Hence `residue_digamma` gives
\((z+n)\psi(z)\to-1\).

## Parity and the removable singularity

Negating \(s\) interchanges the first two digamma terms of `gammaOne`
and also interchanges the last two. This proves
evenness for every \(s\). Off the even integers, both \(s/2\) and \(-s/2\)
avoid the poles of \(\psi\). Applying `Complex.digamma_apply_add_one`
to each argument adds two opposite reciprocals. Their cancellation gives
`gammaOne s = gammaOneReg s`.

The four arguments in `gammaOneReg` can equal \(-m\), for \(m\ge0\),
only when \(s\) is respectively \(-2m-2, 2m+2, -2m-1, 2m+1\).
Thus `analytic_reg` composes four analytic functions at every point
outside the nonzero integers. In particular the shifted expression is
analytic at zero, where the original expression involves the assigned
value `Complex.digamma 0 = 0`. By `Complex.digamma_one` and
`Complex.digamma_one_half`, the shifted expression gives
\[
  \texttt{gammaOneReg}(0)=\tfrac12\bigl(\psi(1)-\psi(1/2)\bigr)
  =\tfrac12\bigl(-\gamma-(-\gamma-2\log 2)\bigr)=\log 2.
\]

## Residues at nonzero integers

For \(z=cs+d\), \(c\ne0\), if \(ck+d=-n\) then \(z+n=c(s-k)\).
The affine map carries a punctured neighbourhood of \(k\) to one of
\(-n\), so `residue_comp` yields \((s-k)\psi(cs+d)\to-1/c\).
At a regular argument `regular_comp` gives limit zero by continuity.

For \(k>0\), the two arguments with slope \(1/2\) are positive at \(k\).
Of the arguments with slope \(-1/2\), exactly one is a nonpositive integer.
`residue_pos` distinguishes the two cases.

| Positive integer | Singular term before its coefficient | Limit after multiplication by \(s-k\) | Coefficient in `gammaOne` | Residue |
| --- | --- | --- | --- | --- |
| \(2n\), \(n\ge1\) | \(\psi(-s/2)\) | \(2\) | \(1/4\) | \(1/2\) |
| \(2n+1\), \(n\ge0\) | \(\psi((1-s)/2)\) | \(2\) | \(-1/4\) | \(-1/2\) |

For \(s\to-k\) with \(k>0\), use \(t=-s\) and evenness to write
\((s+k)\Gamma_1(s)=-(t-k)\Gamma_1(t)\). The residue changes sign.
Together these punctured limits give `gammaOneResidue k`, namely
\((-1)^{|k|}\operatorname{sgn}(k)/2\), for every nonzero integer \(k\).
