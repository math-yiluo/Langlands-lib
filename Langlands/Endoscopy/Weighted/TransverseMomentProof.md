# The first moment per unit of projected coroot length

`transverseMoment` proves `TransverseMomentStatement` for the given
unramified quotient and characteristic. The parameter has unit Levi
root values and one transverse pair outside the Levi, with a specified
rational value of order one on the chosen root $i$. For arbitrary
coefficients on the rational classes, the normalized root moment equals
$$
  (1-q^{-1})\,\operatorname{mass},
$$
where $q$ is the residue cardinality and the mass uses the same
coefficients and orbit measures. This is a local calculation from the
root homomorphism and the radical integration formula.

Choose a root face $P$ with zero set the smallest invariant Levi
containing $S$ and $i$. Let $d$ be the norm of its projected coroot.
By independence of the face direction and parabolic descent, the
weighted root Levi value is the integral of the face weight over the
original ambient orbits. Compute this integral using the **positive
refining chart** of $P$.

* In the Iwasawa decomposition, left multiplication by the base Levi
  and right multiplication by integral points preserve the face weight.
  For the remaining radical element the weight vanishes on the integral
  subgroup. On the lattice support in the nonintegral part,
  `oppositePole_of_representatives` supplies an opposite factorization.
  Indeed `RootFaceShell` gives the $q$ distinct supported cosets at each
  integral Levi translate, and the discriminant factor ratio is $q$
  by `chart_ratio_of_transverse`. The face weight there is $d$ by
  `faceWeight_of_oppositePole`. This proves `shellWeight_of_rootFace`.
* The face weight on each orbit is nonnegative and locally constant.
  `CellRow.Comparison.shell_measureAt` evaluates its integral with the
  ambient discriminant factor and the given coefficient. The integral
  subgroup accounts for $1/q$ of the unweighted contribution. The
  result is $d(1-q^{-1})$ times the unweighted integral for that class.
  Summing gives `rootFaceIntegral`.
* As $i$ lies outside $S$, `corootPoint_ne_zero` gives $d\ne0$.
  Dividing the root Levi value by $d$ gives the stated moment.

The argument uses the one-dimensional relative space of the root face
and permits arbitrary ambient relative rank. The proof of
`rootMoment_of_transverse` uses the integral pinning, the invariant
frame, the toral description and the specified root conditions. It
requires no further use of the two prime exclusions or the separate
integrality and rational order hypotheses in the statement.
