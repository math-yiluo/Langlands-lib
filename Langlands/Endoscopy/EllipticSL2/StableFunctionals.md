# A family of regular stable integrals on SL₂

This module recasts the regular stable data used in `RealStability` and
`PadicRegular` in a form shared by both cases. The two rational elliptic
classes are those of Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, §2.2 and Example 3.37 (pp. 52–53, 74–75). The characterization
and the action of the center are derived using the quotient measures and
integrability results of the elliptic and split orbit calculations.

## Which functionals occur

For a fixed measure \(\mu\) on \(\mathrm{SL}_2(F)\),
`IsRegularStableFunctional` admits the following evaluations of a function.

* At a regular point of a nonsplit quadratic norm-one torus and a non-norm
  label, take `ellipticSum`, the sum of the two integrals over the group.
* At a regular split element, take the orbital integral with any quotient
  measure compatible with \(\mu\) and a right invariant Haar measure of the
  centralizer.

The evaluations are defined by integrals on functions. `add_smul` proves
linearity for continuous compactly supported functions over a proper
nontrivially normed field with Borel Haar measure on the group. It uses
`integrable_groupOrbit` for both elliptic classes and `integrable_splitOrbit`
for the split orbit.

## Equivalence with geometric stable integrals

In characteristic zero, assume `LocalClasses` for every nonsquare. Then
`sameStable_iff_eq_functionals` characterizes equality of all the geometric
elliptic stable integrals and regular split integrals for two continuous
compactly supported functions by equality on this family.

The elliptic stable integral equals `ellipticSum` divided by the torus mass
by `Geometric.stableIntegral_eq` and `CompatibleOrbits.orbitValue_eq`.
Thus equality of the sums suffices for every compatible choice. For the
converse use the algebraic closure and compatible orbit measures obtained
from Haar probability measure on the torus. The split condition is unchanged.

## Central translation

For \(Jf(x)=f(-x)\), `IsRegularStableFunctional.neg` proves that
\(L\circ J\) belongs to the family whenever \(L\) does. In the elliptic case
multiply the torus point by \(-1\). In the split case negate the matrix and
its eigenvalue. The centralizer subgroups are equal. To carry the measures
across this equality, `realizesOrbit` expresses the integral on a quotient
by a separate subgroup variable and specifies its integrand on representatives.
The identity \(x^{-1}(-\delta)x=-(x^{-1}\delta x)\) then identifies the two
integrals with the same compatible measures.
