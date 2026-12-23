# The real and complex split identities with a continued target

This is the split root calculation for the archimedean reduction of
AGIKMS v3, §2.6, pp. 52–53, with the pinned integral and direction of
the local coefficient equation from §2.7, Proposition 2.7.3.

Let $f$ be continuous on $\mathrm{SL}_2(F)$ and satisfy `Split.UpperLaw`
for the given character of exponent $v$ and parameter $s$. Write $u=s+v$.
Use the scaled additive character of parameter $a\ne0$ and Haar scale
$c>0$. The two results have the following ranges.

| Theorem | Field | Haar scale | Strip |
| --- | --- | --- | --- |
| `RealRoot.continuedComparison` | $\mathbb R$ | $c^2=\lvert a\rvert$ | $0<\Re u<1$ |
| `ComplexRoot.continuedComparison` | $\mathbb C$ | $c=\|a\|$ | $0<\Re u<1/2$ |

In both cases let $T$ denote `SL2.intertwine`, $\Omega$ denote `SL2.omega`,
and $\gamma$ denote `gammaValue` at the indicated regular point. The
conclusion `Split.ContinuedComparison` includes the following facts.

* The source chart is integrable. The integral defining $Tf$ converges
  absolutely on the full group and $Tf$ is continuous.
* There exists a `Split.Continuation` of the Jacquet integral for the
  bottom row deformation of $Tf$. It is analytic on $\Re z>0$ and
  continuous from that half-plane at zero.
* Every such continuation $J$ satisfies $J(0)=\mathrm{stableOmega}(Tf)$.
  By `ContinuedComparison.coefficient` this gives
  $\gamma J(0)=\Omega(f)$. The lemma `evaluate` expresses the result as
  `LocalCoefficientAt` for a functional taking this boundary value on $Tf$.

For real dimension $d$ the source norm exponent is $d(1+\Re u)>d$.
The reflected upper triangular law gives exponent $d(1-\Re u)>d-1$
for $Tf$. These are exactly the bounds needed for `Comparison.of_bounds`.
The first gives ordinary convergence and continuity. The second gives
the logarithmic moment. The translated difference is integrable by
`ArchimedeanSplitComparison`, so `UpperNorm.continuation` applies. For
any continuation, `Continuation.translate` with the shift chosen in
`SL2.stableOmega` identifies its boundary value, and the translated
comparison supplies the gamma factor. The result concerns the split
chart and the indicated deformation of the target section.
