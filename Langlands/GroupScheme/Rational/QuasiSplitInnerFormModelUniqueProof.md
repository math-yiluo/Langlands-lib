# Uniqueness of quasi-split inner models over fields

`Langlands.GroupScheme.quasiSplitInnerFormModelUnique` proves
[`QuasiSplitInnerFormModelUniqueStatement`](QuasiSplitInnerFormModelUniqueStatement.md).
Given an isomorphism $e:G\cong G'$ over a field $k$, with $G$ connected reductive,
the quasi-split models of any two presentations of $G$ and $G'$ are isomorphic
over $k$. The isomorphism need not be specified in advance.

The proof applies the uniqueness part of
[`reductiveSemilocalQuasiSplitInnerForm`](../Reductive/SemilocalQuasiSplitInnerFormProof.md),
the semilocal result of Conrad, *Reductive group schemes* (2014), Proposition
7.2.12, to $\operatorname{Spec} k$. That result compares inner forms of a
single group using an action of its quotient by the full centre.

First `IsQuasiSplit.isRelativeQuasiSplit` takes the geometric Borel supplied
by quasi-splitness over $k$. It is a relative Borel over the field spectrum
by `IsGeometricBorelSubgroup.isRelativeBorelSubgroup`, and connected
reductivity over $k$ supplies relative reductivity.

Now consider a presentation of $H$ with model $M$ and an isomorphism
$H\cong G$. The given family goes from $M$ to $H$ over a finite Galois
extension. Its spectrum is an étale surjective cover. Postcomposing the
family with $H\cong G$ preserves its discrepancy. Indeed, for any two
points of the cover, use the given adjoint cocycle value. Its naturality
identifies its pullback to every refinement with the value at the two
refined points. The defining discrepancy equation then still holds after
postcomposition. This proves `QuasiSplitInnerForm.isEtaleInnerForm_of_iso`.

Choose an adjoint quotient of $G$ by `adjointQuotientExistence`. Both
this quotient and the given quotient of $M$ are fppf quotients by the
full centre, and both actions pull back to conjugation.
`QuasiSplitInnerForm.model_isEtaleInnerForm` therefore uses
`AutomorphicAction.IsEtaleInnerForm.symm` to exhibit $M$ as an inner form
of $G$ for the chosen action. Apply this construction to the first model
using the identity of $G$, and to the second using $e^{-1}$. Semilocal
uniqueness now gives the required isomorphism over $k$.
