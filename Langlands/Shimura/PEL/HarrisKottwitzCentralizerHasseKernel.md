# Local conjugacy and the centralizer Hasse kernel

Let \(G\) be a group scheme over a number field \(F\), let \(x\) be a
rational point, and let \(j\colon I\to G\) represent its centralizer.
`LocallyConjugateClasses` quotients the rational points conjugate to \(x\)
over \(\overline F\) and over every completion \(F_v\) by rational
conjugacy. The equivalence
`locallyConjugateClassesEquivRelativeHasseKernel` identifies this quotient
with the fibre of the distinguished point under
\(\ker^1(F,I)\to\ker^1(F,G)\).

The centralizer of the transported point is represented by the pullback of
\(j\). On the pulled-back cover, the centralizer cocycle of the transported
conjugator agrees with the pullback of the original cocycle. Effective
epimorphy of the cover lets the conjugacy classification compare that
cocycle to the identity conjugator's cocycle. Thus local conjugacy is
equivalent to triviality of the centralizer cocycle after base change.
For a number field, the algebraic-closure cover and its pullbacks to the
completions are faithfully flat and quasi-compact.

The map on rational conjugacy classes sends a representative to the
class of its centralizer cocycle. Its image in the ambient group is the
coboundary of the geometric conjugator. For surjectivity, a cocycle
representing a class in the relative kernel admits an ambient
trivialization. Conjugating \(x\) by this trivialization gives a point
that descends to \(F\). Local triviality ensures the descended point is
locally conjugate to \(x\). The general conjugacy classification gives
injectivity. This implements the cohomological fibre underlying
Kottwitz (1986), §9.6, equation (9.6.2), with local conjugacy stated over
the individual completions.
