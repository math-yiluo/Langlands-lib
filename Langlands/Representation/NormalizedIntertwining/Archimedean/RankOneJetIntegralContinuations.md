# Weighted root integrals on compact test jets

The real root coordinate \(x\) has inverse cotangent angle
\(\alpha(x)=\pi/2-\arctan x\) in \((0,\pi)\). `cotangentMellinWeight`
is \((\sin\alpha(x))^{u+1}\). The complex root coordinate \(z\) uses the
measurable pair \(((1+\|z\|^2)^{-1/2},\arg z)\) and `polarMellinWeight`
is \((1+\|z\|^2)^{-u-1}\). Both weights are integrable for
\(\operatorname{Re}u>0\). The real claim follows from the cotangent
integrability theorem with constant amplitude \(1\), and the complex claim
is the zeroth monomial moment.

The two continuation theorems use compact jets of order \(q>N+1\)
on a real normed chart with complex Banach coefficients and compatible real
scalar action. In the real case the evaluation point is \(B(\alpha(x))\)
for a \(C^{N+1}\) map \(B\). In the complex case the evaluation point is
\(B((1+\|z\|^2)^{-1/2},\arg z)\) for a continuous \(B\) that is \(C^{N+1}\)
on \((-1,1)\times\mathbb R\). For each jet, the operators recover the
weighted integral times \(\prod_{j=0}^N(u+j)\) in the real case and
\(\prod_{j=0}^N(2u+j)\) in the complex case on \(\operatorname{Re}u>0\).
The operator families are holomorphic in norm for
\(\operatorname{Re}u>-(N+1)\) and \(\operatorname{Re}(2u)>-(N+1)\),
respectively.

The proofs use `CompactTestJetMellinOperators` by verifying the cotangent
and polar amplitude identities for these weights and point maps. On the
polar chart, the right inverse identity recovers the positive radius and
the angle. The principal argument is measurable and evaluation of a fixed
jet depends continuously on the chart point. This gives strong
measurability of the weighted kernel for the polar operator specification.
