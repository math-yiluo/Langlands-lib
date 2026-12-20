# Scalar action for one presentation from the distributional relation

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.10, Lemma 1.10.2 and its proof, pp. 31–32. The two statements isolate the implication from (A-LIR) to (LIR) and its finite-order input in the [packet-table formulation](LocalIntertwining.md).

Fix the operator data `R` over transfers `D` for the packet table `B`. Choose a presentation `p` of `x`. Write $T_{z,c}$ for `R.selfMap p z c`, including the extension, on the actual normalized induction from residual class $c$. The positive-power condition is

$$\forall z,c\quad \exists n>0,\qquad T_{z,c}^n=1.$$

`FiniteActionOrderStatement` deduces this condition if a map from words to a finite group $H$ is given and on each inducing class the operators are the values at those group elements of a monoid homomorphism from $H$ to the linear endomorphisms of the induction. Indeed, the order of each element gives such an exponent. The universe of $H$ is independent of the other universes. This separates the use of multiplicativity on p. 32 from the construction of the action via normalizations and the extension law.

`ActsOfALIRStatement` uses one occurrence correspondence `N` for `p`. Assume `R.Realizes p N` (a splitting and pairing restriction), `N.MultiplicityFree` (distinct classes within each induction) and `N.Disjoint` (no common constituent for distinct occurring inducing classes). Repeated occurrences of the same class are allowed in either packet. The other hypotheses are `B.Paired x`, `B.Independent x`, `D.ECR2 x`, `R.ALIR x` and the positive-power condition for this presentation. Independence concerns characters on the full Schwartz–Bruhat test space with the Haar measure of the table. The implication uses the packet comparison in `ALIR` together with ECR2. The paper assumes ECR1 as part of the packet setting, but the principal transfer identity is unnecessary for this deduction.

The conclusion `R.Acts p N` says that for every word $z$ and induced occurrence $j$, with inducing class $c$ and matched target occurrence $i$, one has

$$T_{z,c}(\iota y)=\langle s_z,\pi_i\rangle_\psi\,\iota y$$

for **every** intertwining map $\iota$ from the model of that constituent into the induction and every vector $y$. The component in the sign is `p.component z`. On the transfer side `ALIR` uses its shift by the Arthur element. The positive-power hypothesis ensures that the scalar obtained by Schur's lemma has modulus one, so equality of its value with the average of the signs forces every sign in that fibre to agree. [Scalar comparison](../ScalarComparisonStatement.md) includes the obstruction from opposite signs when the modulus condition is dropped.
