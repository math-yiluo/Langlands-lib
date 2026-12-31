# Proof of the kernel implication from isolated sums

`FiniteEpsilon.finiteIsolation` proves `IsolationStatement`. The argument
follows Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, pp. 1237–1239, from the vanishing sum (2) to the kernel
implication (3). The finite expansion and its vanishing for the required
tests enter through `reached`.

## A single zero and two separating places

Fix a term \(x\) and write \(c_{x,j}\) and \(d_{x,j}\) for its transferred
constant and epsilon forms at \(j\). Suppose \(c_{x,i}(f_i)=0\).
In `single_zero`, the first two identities of `FiniteEpsilon.Statement`,
applied with `AlmostAuxiliaryRestriction`, evaluate the constant tensor
and each summand of `Family.total`. The full product multiplying \(b_x\)
vanishes. For any distinguished place \(j\ne i\) the product over the
complement of \(j\) still contains the zero at \(i\). Hence the term is
\[
 a_x d_{x,i}(f_i)\prod_{j\ne i} c_{x,j}(f_j).
\]

For a competitor \(y\), `Expansion.Separates` either supplies zeros of
\(c_{y,j}(f_j)\) at two distinct places or supplies two character
mismatches. At each such mismatch, the test is projected onto an ambient
extension of the chosen Levi character. `mismatch_zero` applies the
auxiliary evaluation formula of `SharpConstant.Statement` with
`SharpProjectionStatement`. The competing character differs from the
chosen one, so the formula gives zero. In either case, `isolate` applies
the single-zero identity to \(y\) at the first place. The remaining
product contains the second zero. Thus every competitor vanishes,
regardless of its epsilon values, and the finite sum equals the chosen term.

## From a reached row to the multiplier

Fix a reached auxiliary row and an allowed test in the kernel of its
constant form. For this test, `reached` gives a family \(f\) and a vanishing
sum with a separated term \(x\). The equalities of the input, elliptic
index and auxiliary row identify the given kernel condition with
\(c_{x,i}(f_i)=0\). The displayed expression therefore equals zero.
Since \(a_x\ne0\) and every factor in the remaining product is nonzero,
\(d_{x,i}(f_i)=0\). This proves (3) for every allowed test at the row,
hence membership in `PadicKey.kernelLocus`. The proof uses no multiplier
identity in this step.

If the reached rows are dense for each elliptic entry, so are the kernel
loci by inclusion. Under `PadicKey.LocalCondition`, `PadicKey.DenseCriterion`
then gives `KeyOne` and the unique locally constant multiplier on the
projected rows normalized to zero wherever the entire constant form vanishes.
