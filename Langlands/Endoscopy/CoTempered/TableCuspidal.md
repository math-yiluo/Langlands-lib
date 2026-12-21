# Jacquet tests at a discrete tempered entry

This module constructs `JacquetSpectrum.Tests` on the spectrum of a packet table. It follows the first claim of Theorem C.4.3 and the sufficiency argument in Corollary C.4.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, [*Local intertwining relations and co-tempered A-packets of classical groups*](https://arxiv.org/abs/2410.13504v3), pp. 174–176. The tests are for the smooth representation chosen by the table at a tempered occurrence $\sigma$ of good parity. Its labeled blocks form the multiset $\phi$. The labels are required to be distinct, and the duality on the base classes must fix each class occurring at length one.

## Positive exponents

For a missing $(\rho,d)$ with $d\ge 2$, `TableJacquetData.AbsentTransfer` supplies a stable subspace for the operator, containing the unweighted packet sum, with vanishing first twisted derivative of its transfer. In `first_zero_of_transfer` the source and target in `StableSubspace.diagram` are the same packet. The divided power of order zero is the identity and that of order one is the operator itself. Thus `TwistedJacquet.member_above` applies with $k=0$, as in Lemma C.3.1. Injectivity of transfer gives vanishing on the stable sum, and nonnegative integral multiplicities give vanishing on each occurrence. By `jac_ne_zero_iff`, an actual Jacquet occurrence at $(d-1)/2$ would contradict this vanishing. This proves `TableJacquetData.firstClaim`.

For a present block of multiplicity one, `SimpleComparison` specifies the shortening, uniqueness of the residual group for any available Levi of the given rank, the source and target pairing properties, target character independence, the determinant comparison for an even orthogonal target and the supported character identity. `SimpleComparison.top` reduces the path of length one to the given Levi condition and applies `TableShortening.topOfSupported`. The higher factorial divisibility premise is vacuous.

## The unitary exponent

`TableJacquetData.UnitarySupport` is an input on actual constituents with factor `D.seg ρ 1`. For such a constituent with residual label $q$, it asks for a tempered occurrence of good parity with code $q$ and parameter $\phi_0$ satisfying

$$\phi=\{(\rho,1),({}^c\rho^\vee,1)\}+\phi_0.$$

Here the function `dual` represents conjugate duality. This hypothesis packages the residual temperedness and the parameter comparison for unitary induction. `unitary_zero` extracts a nonzero coefficient from a putative nonzero first derivative and uses the actual Jordan–Hölder counts to obtain the constituent. The displayed decomposition contradicts `ECR.no_unitary_pair` since the two added entries coincide and $\phi$ has no repetitions. `strict` uses good-parity support to attach any occurrence at exponent zero to a base class and `jac_ne_zero_iff` at $d=1$ to exclude it. Casselman's nonnegative bound therefore becomes strict.

`TableJacquetData.tests` combines the two positive-exponent cases, `detectsFirst`, strictness and the half-integrality part of `GoodParitySupport`. The hypotheses include the match of maximal parabolics with the Levi table, actual Jacquet counts, admissibility, attachment and rank properties, injectivity of the occurrence code, both packet comparisons, the unitary support calculation, the nonnegative bound and good-parity support. The proof does not establish these hypotheses for a particular classical group. To deduce cuspidality with `JacquetSpectrum.Alternates.cuspidal` one also needs the alternating generator conditions and detection of nonzero Jacquet modules by maximal cuspidal GL occurrences for the chosen parabolic family.
