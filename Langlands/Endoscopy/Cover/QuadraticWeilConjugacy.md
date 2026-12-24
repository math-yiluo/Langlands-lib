# Character and flip coordinates of the elliptic comparison

This calculation combines `SL2Comparison` and `QuadraticWeilMatrix` in the
relative group with coordinates $w=a j^i$, where $j$ is `flipLift d u` and
$i$ is zero or one. It gives a matrix form of the inverse restriction in the
elliptic example of Langlands–Shelstad, *On the definition of transfer
factors*, §1.1, using the comparison order of §3.5.

For any character $\theta$ of the norm-one group and any dual torus point
$b$, `relativeParameterAt` multiplies the normalized `relativeParameter`
by $b$ on the odd coset. This defines a cocycle since the odd action inverts
$b$. The value at $j$ is $b$, and on unit lifts the normalized parameter is
unchanged. In characteristic zero with `LocalClasses d` and a non-norm $u$,
`relativeCocycleEquiv` is the bijection

$$c\longmapsto(\operatorname{relativePair}(c),c(j)).$$

Indeed the coboundary relating a cocycle to its normalized parameter is one
on the even coset and constant on the odd coset. Evaluating at $j$ identifies
that constant. In the reverse direction, Hilbert 90 and the evaluation on
unit lifts recover the prescribed character. This is a bijection of sets of
algebraic cocycles and character data, with no continuity asserted.

Suppose also that `SL2.IsChoice C χ s` holds on the relative group with a
topological group structure, that the lifts are `unitLift d u`, and that χ
satisfies `IsChi`. For **every** comparison for these choices,
`relativeComparison_pair` applies `SL2.pair_eq_inverseRestriction` after
replacing the pairing by `relativePair`. The resulting formula
`relativeComparison_eq` determines the cocycle from its flip value and χ.
`relativeComparison_conjugate` gives a single simultaneous torus conjugator
from the normalized χ-data formula to the ambient matrix part.

More precisely, `relativeComparison_conjugate_iff` identifies all such
conjugators $j_{\widehat T}(t)$ by the equation $t^2=c(j)^{-1}$.
`relativeMatrix_conj_iff` turns the matrix identity into a coboundary
identity, whose value at the flip gives necessity. The two parity cases
in `relativeComparison_eq` give sufficiency. At $t=1$ this shows that the
homomorphisms agree exactly when $c(j)=1$.
