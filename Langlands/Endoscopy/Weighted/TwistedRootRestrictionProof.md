# Twisted root coefficients on an intermediate center

`Langlands.Endoscopy.Weighted.Unramified.twistedRootRestriction` proves
[`TwistedRootRestrictionStatement`](TwistedRootRestriction.md). Its two
conclusions are a projected vector identity at every final label and an
equality of signed coefficients throughout a neighborhood of the specified
torus point.

## Projecting the ordinary coefficients

Write $V_H=D.\mathrm{relative}\ H$, $U=V_L^\perp$, and let $P$ be
orthogonal projection onto $U$. The root labels in `CentralizerRootData`
form a square with ordinary restriction $p:B\to A$, twisted restriction
$q:\Omega\to\Omega'$ and vertical maps $s:B\to\Omega$, $r:A\to\Omega'$.
The hypotheses give $r\circ p=q\circ s$ and $\nu\pi=P\mu$ for the
corresponding linear maps.

For $y_j\ne 0$, apply [`rootCoefficientInduction`](RootCoefficientInductionProof.md)
to the two expansions, compatibility of integral multiples, distinctness of
the first directions and the subgroup comparisons. It gives
$\sigma_a=\sum_{p(b)=a}\pi(\rho_b)$. Substituting this into the final
twisted vector and regrouping gives

$$
\begin{aligned}
d_j y_j
 &= \sum_{r(a)=j}\nu(\sigma_a)
  = \sum_{r(p(b))=j}\nu\pi(\rho_b) \\
 &= \sum_{q(s(b))=j} P\mu(\rho_b)
  = \sum_{q(i)=j} P\left(\sum_{s(b)=i}\mu(\rho_b)\right)
  = \sum_{q(i)=j}P(c_i x_i).
\end{aligned}
$$

`rootSum_map_rootSum` proves the regrouping with `map_sum` and
`Finset.sum_fiberwise_eq_sum_filter`. The last step uses the source
expansion only at indices with $y_{q(i)}=y_j\ne 0$. In the other case,
$y_j=0$, every summand is $c_i P x_i=c_i y_j=0$, which gives the same
identity without either expansion. This proves `twistedVectors`.

## From the base point to a neighborhood

Fix $L\le R$ with `HasFlats D L R x`. At $a_0,b$ use
[`BasisRestriction.restriction`](BasisRestrictionProof.md) with the vector
identity and the given agreement of character evaluations. In this step
$P x_i=y_{q(i)}$ allows cancellation of each nonzero $y_j$, giving
$d_j=\sum_{q(i)=j}c_i$. For a nonempty fiber the common logarithm
factors out of the sum of weights. An empty fiber forces $d_j=0$ when
$y_j\ne 0$. This compares the induced coefficient at $a_0$
with `onFlat` on $V_R\cap U$ at $b$.

It remains to compare the induced coefficients at $a$ and $a_0$.
`BasisRestriction.projection` writes both as ordered moments of degree
$\dim V_R-\dim V_L$ on the same list $y\circ q$. For $y_{q(i)}\ne 0$,
the character hypotheses imply that
$\chi_i(a_0)-\chi_i(a_0)^{-1}\ne 0$. The difference is continuous in
$a$, and the residue-normalized absolute value is locally constant away
from zero. Thus `weight_near` gives local constancy of
$c_i\log|\chi_i(a)-\chi_i(a)^{-1}|_F$.

`moment_near` takes a common neighborhood over the finite subtype of
indices with nonzero projection. Every tuple of nonzero Gram volume is
linearly independent, so all its factors agree there with their values at
$a_0$. Tuples of zero volume contribute zero at both points. This also
covers degree zero, where the product over the empty tuple is one.

## Source and scope

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
II.1.4 (4), p. 193, and II.1.5, p. 194, give the ordinary induction and
twisted vector formulas used in II.1.7 (11), p. 203. For the coefficient
limit (9), pp. 202–203, the book passes through the family identity (10).
The Lean proof works directly with the signed basis expression of II.3.2,
pp. 281–282. It proves local equality for these coefficients over a
nonarchimedean local field of characteristic zero. The identification of
the supplied data with centralizer orbits and the limits of orbital
integrals are separate geometric and analytic questions.
