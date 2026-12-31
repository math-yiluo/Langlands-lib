# The analytic criterion for normalized Jacquet exponents

`Langlands.Aubert.General.RepresentedParabolic.normalizedExponentAnalyticTempered`
proves [the normalized exponent criterion](NormalizedExponentAnalyticTemperedStatement.md).
For the stated admissible, unitarizable, finite-length representation of
$H=G(F)$, the closed cone test over all represented rational parabolics is
equivalent to analytic temperedness modulo $Z(H)$ of every irreducible smooth
subquotient. The analytic side uses `Measure.haar` on the Borel quotient by
the full group center. All three representation carriers have the same
arbitrary universe.

## From exponents to coefficients

Let $B$ embed in the given representation and surject onto an irreducible
representation $\tau$. The normalized exponent condition passes to $B$ and
then to $\tau$ by the intertwiner results in `NormalizedTemperedSubrepresentation`
and `NormalizedTemperedQuotient`. In particular $\tau$ is admissible.
Admissible Schur theory supplies a locally constant scalar central character.
`normalizedTemperedCentralCharacter` shows it has norm one on the entire
center, and local constancy gives an open kernel. This argument allows each
subquotient to have its own character.

Apply [analytic sufficiency](TemperedSufficiency.md) to $\tau$. The
[standard ray estimates](TemperedLatticeRay.md) bound normalized eigenvalues
by one and give strict growth of the inverse half modulus on each proper
ray. The [weighted lattice bound](TemperedLatticeDecay.md) uses this growth
to obtain a strict rate for each power $2+\varepsilon$, which suffices for
the Cartan integral on the central quotient.

## From coefficients to exponents

Compact open subgroups are cofinal. By `admissibleUnitarySemisimplicity`
the given representation is algebraically semisimple. Every irreducible
quotient occurs in the hypothesis by taking the embedding to be the identity.
[Analytic necessity](TemperedNecessity.md) gives the normalized exponent
condition on each such quotient, using the
[closed chamber test](TemperedChamber.md).

To see that these quotients detect the exponents, take a nonzero generalized
weight vector in the normalized Jacquet module and lift it to a vector $v$
in the original representation. Following the direct-sum argument of
`JacquetSummandDetection`, use a group-algebra isomorphism with a direct sum
of simple modules. The coordinate projections $q_i$ and inclusions $j_i$
are smooth intertwiners. Each $q_i$ is onto, and only finitely many terms
occur in $v=\sum_i j_i q_i v$. If every projected vector had zero class in
coinvariants, functoriality for the inclusions and linearity would force the
class of $v$ to vanish. This proves
`SmoothRep.exists_irreducible_projection_coinvariants_ne_zero`.

The normalized Jacquet map induced by a detecting projection preserves the
generalized weight space, so the same exponent occurs on that irreducible
quotient for the same parabolic, Levi, split component and radical. Its cone
membership applies to the original exponent for every compatible presentation.
Existence of presentations follows separately from
`parabolicRootPresentationExistence`, including when there are no exponents.
This covers the zero representation. Finite support of each vector suffices
for the argument, so the finite-length hypothesis is retained in the statement
without being used in the proof.
