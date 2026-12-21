# Unipotent basis evaluations on admissible tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §9,
pp. 130–131, extracts coefficients from (9.3) and (9.4) with $V=S$.
After separating the central translates one still needs independence
on a restricted space of tests. `AdmissibleUnipotentIndependenceStatement`
formulates this step at the identity translate when $S$ contains a finite
place. The admissibility test and the support condition on distributions
come from *A stable trace formula I. General expansions*, §1, pp. 15–17.

## Statement

Let $G$ be a global $K$-group over a number field with central data
$(Z,\zeta)$. Let `T` be a space of geometric tests at $S$ and `D` a
`DistributionBasis` on it. Fix a finite place $v\in S$. Write $W_v(x)$
for `GlobalKGroup.weylCoefficients`, the coefficient sequence, starting
in degree zero, of $\det((1+X)I-\operatorname{Ad}(x_v))$ in $F_v$.
Give the sequences the product topology. Assume the following.

* `CompactModTorus` requires that the support of each test, taken with
  closure on the height domain, lie in the $Z_S$-translates of a compact
  subset of that domain.
* `WeylCutoffs` requires that multiplying a test by the indicator of
  $W_v^{-1}(U)$ for any clopen set $U$ of sequences gives another test.
* In the part $p$ under consideration, every invariant basis vector
  belongs to `D.Γunip`. Its semisimple class is the identity modulo
  $Z_S$ in its component.

Every test $f$ then has an admissible replacement $g$ with the same
values under **all** distributions in `D.U p`. In particular the
invariant basis evaluations in that part are linearly independent as
functions on `T.adm`.

For the unstable case, `StableFibreKernels` says that `D.stablyNull` is
the common kernel of a family of linear forms, each supported on a single
fibre of $W_v$. Support means vanishing on tests with support disjoint
from that fibre. The intended forms are stable orbital evaluations,
since the adjoint polynomial is constant on a stable class and invariant
under the central torus. With this hypothesis the same replacement
preserves stable nullity. Assume also `D.StableSpan`, which identifies
the forms in each part annihilating `D.stablyNull` with the span of
the stable basis vectors there. Then the extended basis evaluations
in $p$ with indices outside `D.Δ` are linearly independent on
`T.adm ⊓ D.stablyNull`.

## Reason for the cutoff

On an orbit with identity semisimple class modulo $Z_S$, the central
factor acts trivially in the adjoint representation and the remaining
factor acts unipotently. Thus $W_v$ is the sequence for $X^d$, with $d$
the Lie dimension. One can take the union of neighbourhoods for the
finitely many component dimensions.

For a fixed $f$, each Weyl coefficient on its support is bounded in a
compact set at every place of $S$ by continuity and central invariance.
Only finitely many $S$-integers can satisfy those bounds, by discreteness
and closedness of the principal adeles. For each $0\le n\le d$, choose a
clopen neighbourhood of the coefficient of $X^d$ in degree $n$ at $v$
excluding the other possible rational values. Exclude zero in degree
$d$. In the resulting cylinder every diagonal polynomial integral away
from $S$ coming from the support has initial coefficients $0,\ldots,0,1$.
Its lowest nonzero coefficient is a unit away from $S$, exactly the
arithmetic condition in `Admissible`. This also excludes the zero tuple.

The cylinder is clopen. Cutting by its indicator keeps the **closed**
support inside the prescribed region, and the difference from $f$ has
support disjoint from the unipotent fibres. Thus the argument accommodates
transverse derivatives. On any other single fibre, either the cut test
or its difference from $f$ has support disjoint from the fibre. This
explains preservation of the common kernel. A relation on admissible
unstable tests consequently gives a vector in the stable span whose
coordinates are supported outside the stable indices, so it is zero.

This module states the restriction result. It leaves the analytic test
space hypotheses and the identification of the stable kernel explicit.
It does not separate different central translates, enlarge $S$, or assert
independence for a purely archimedean $S$.
