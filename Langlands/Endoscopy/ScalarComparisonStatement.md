# Comparing scalar and distributional identities with multiplicities

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Lemma 1.10.2 and its proof on pp. 31–32, compare (A-LIR) and (LIR). `ScalarComparisonStatement` states the finite linear algebra step once both distributions have been expanded. It allows repeated packet occurrences.

Let $S$ be a finite set of classes with linearly independent complex characters $\Theta_s$ on a test set. Take finite sets $I,J$ and maps $p:I\to S$, $q:J\to S$ with equal fibre cardinalities at each class. Take signs $e_i\in\{1,-1\}$ and scalars $c_s$ of absolute value one on the image of $p$. For $d\ne 0$ the proposed equivalence is
\[
 d\sum_{i\in I} e_i\Theta_{p(i)}=d\sum_{j\in J}c_{q(j)}\Theta_{q(j)}
 \quad\Longleftrightarrow\quad
 \forall i\in I,\ e_i=c_{p(i)}.
\]
`expansion` forms each side as a function of the test. In the intended application $d=[G:G^\circ]^{-1}$, $I$ enumerates the packet with labels evaluated at $s_u$, and $J$ enumerates constituents separately for each inducing occurrence. Multiplicity-free induction and disjointness for inequivalent inducing representations enter the source's identification of coefficients. The statement takes the resulting fibre counts and the class dependence of the operator scalar as inputs. The unit-norm condition is the consequence needed from the root-of-unity argument.

The statement leaves the character expansions, independence, multiplicity comparison and operator properties to the representation-theoretic application. The example `opposite_labels` proves that two opposite signs on one class give exactly the expansion for scalar zero, although neither sign equals zero. This explains why independence of characters alone cannot separate repeated occurrences.
