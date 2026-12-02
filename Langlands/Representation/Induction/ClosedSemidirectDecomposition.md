# Comparing two presentations of normalized parabolic induction

Given a `ClosedSemidirect.Triple` and an `Aubert.General.IsSemidirectDecomposition` of
the same subgroups, `isSemidirectDecomposition_projection` identifies their Levi
projections. On a triple factorization \(p=um\), the general projection is \(m\)
because \(m^{-1}p=m^{-1}um\) lies in the radical.

For the trivial radical character and a unimodular \(U\),
`ClosedSemidirect.Character.normalizedInductionIso` compares the normalized smooth
induction of the triple with `Aubert.General.normalizedInductionFunctor`. Unimodularity
identifies the half modulus on \(P\) with the pullback of the half modulus on \(M\).
Both inducing actions of \(p\) are then the half modulus at its Levi part times the action
of that Levi part. `inducingRepresentation_eq` proves this equality of actions. The
comparison and its inverse transport induced functions along the two directions of this
equality.

This comparison follows from the Library definitions of the two inducing representations.
The common normalization is that of Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups I* (1977), §1.8.
