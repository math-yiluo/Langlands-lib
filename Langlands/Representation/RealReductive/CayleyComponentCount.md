# Counting transformed inductions on a zero Levi

The count uses irreducible types on the identity component of a zero Levi.
`R.IsFineComponentSum π δ n` specifies a finite orthogonal decomposition
of the restriction of $\pi$ to the identity component. Each term of $\delta$
is a limit whose singular reflections are unrealized in $R$, and one can
select $n$ terms in distinct conjugacy orbits under the full group of $R$.
The selection need not exhaust the orbits.

## Induction in stages

Let $T$ specify the original induction of an irreducible unitary coefficient
with imaginary exponent. Suppose $P$ has split part contained in that of
$T$, and the regular element of $P$ lies in the closed positive chamber
of $T$. Inside the zero Levi of $P$, form the inner induction for
`P.zeroLeviParabolic T hle` with the transported coefficient and restricted
exponent. Assume `IsFineComponentSum` for this induction on the zero Levi,
and suppose the dimension $d$ of the original commutant is at most $n$.

For a group of inner type,
`hasFineInductionSum_of_zeroLeviComponentSum` proves $d=n$ and gives a
finite orthogonal sum of $n$ irreducible inductions with fine basic data
and imaginary exponents. For full real points,
`hasCayleyDecomposition_of_zeroLeviComponentSum` recovers the singular
coroot data via `hasCayleyDecomposition_iff_exists_fineInductionSum`.
The component decomposition and the upper bound on $d$ are hypotheses.

## Proof

This is the dimension argument for induction in stages from Shelstad's
*Orbital integrals, endoscopic groups and L-indistinguishability for real
groups*, §3.7, expressed using Hilbert sums. The inner coefficient retains
irreducibility and unitarity by the isomorphism of zero Levi subgroups.
The inner group is of inner type and its parameter is imaginary.
`exists_fineInductionSum_of_fineComponentSum` uses the component limit
construction and then applies `card_le_of_pairwiseNonconjugate` to get a
full inner sum of length $m\ge n$. The bound $d\le n\le m$ permits
`hasFineInductionSum_of_zeroLeviParabolic` to refine this into a fine sum
of the same length on the original group.

For the reverse inequality, `IsOrthogonalSumOf.card_le_finrank_commutant`
extends each summand's identity by zero using `extendCommutant`. The
adjoint of an isometric embedding is a left inverse and kills all other
summands by orthogonality. Applying a linear relation to a nonzero vector
of each summand proves linear independence. The finite orthogonal sum has
finite-dimensional commutant by `IsOrthogonalSumOf.finiteDimensional_commutant`.
Thus $m\le d$, forcing equality throughout.
