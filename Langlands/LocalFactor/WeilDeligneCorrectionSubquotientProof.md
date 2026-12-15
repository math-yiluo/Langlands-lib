# Factorization on the inertia-fixed space

`Langlands.LocalFactor.wdCorrectionSubquotient` proves
[`WDCorrectionSubquotientStatement`](WeilDeligneCorrectionStatement.md).
It is a linear algebra consequence of the [Weil–Deligne quotient
construction](WeilDeligne.md) for a single pair \((r,N)\). The coefficient
field \(K\), group \(G\) and carrier have independent universes. For any
normal subgroup \(I\) and any \(\Phi\in G\), let \(F\) denote the action of
\(\Phi\) on \(U=V^I\). Write \(J=(\ker N)^I\) and \(Q=U/J\), with actions
\(F_J\) and \(F_Q\).

## One characteristic polynomial identity

Inside \(U\), `kernelInInvariants` is the preimage of \(\ker N\) under the
inclusion into \(V\). Normality gives the action on \(U\), and monodromy
covariance gives `kernelInInvariants_stable`. The equivalence
`kernelInInvariantsEquiv` exchanges the order of the two subtype conditions.
Conjugating the restriction of \(F\) by this equivalence gives `kernelOperator`
by definition. Likewise the induced `Submodule.mapQ` is `quotientOperator`.

Apply `FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`
from [Semisimplification](../Weil/Representation/Semisimplification.md)
and use `LinearEquiv.charpoly_conj` to obtain
\[
  \chi_F(T)=\chi_{F_J}(T)\,\chi_{F_Q}(T).
\]
The underlying block triangular argument requires only stability of the
subspace. There is no assumption of an invariant complement.

## The three consequences

1. The [Euler polynomial](Euler/Definitions.md) of an operator \(B\) is
   \(P_B(X)=\det(1-XB)\), defined by reversing \(\chi_B\). By
   `Polynomial.reverse_mul_of_domain`, \(P_F=P_{F_J}P_{F_Q}\). This is a
   polynomial identity even over a finite field.
2. Apply the algebra map into `RatFunc K` and invert the product. The
   reciprocal of the kernel factor is precisely `WeilDeligne.rationalLFactor`.
3. Evaluate the characteristic polynomial identity at zero.
   `LinearMap.eval_charpoly` gives \(\chi_B(0)=\det(-B)\), hence
   \(\det(-F)=\det(-F_J)\det(-F_Q)\). The last factor is the constant
   correction `WeilDeligne.quotientDeterminant`.

All three identities concern the sequence \(0\to J\to U\to Q\to0\).
They require no exactness assumption on the operation of taking inertia-fixed
monodromy kernels of Weil–Deligne pairs.
