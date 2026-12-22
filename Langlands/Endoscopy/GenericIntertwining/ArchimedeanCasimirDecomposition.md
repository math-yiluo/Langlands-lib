# Ordering the trace Casimir along a parabolic

Let $D$ be a real linear map from the Lie algebra of a real reductive group
to an associative real algebra, carrying the Lie bracket to the commutator.
For a parabolic pair write $m,a$ for the inclusions of the zero Levi and
split Lie algebras. Write $H_i,H^i$ for the split trace dual bases of
`ArchimedeanSplitQuadratic`, and $N_j,O_j$ for the opposite nilradical
vectors of `ParabolicNilradicalDual`.

`orderedSplitCasimir` is the sum
$$
  S_P(D)=\sum_i\big(D(aH_i)D(aH^i)-2\rho_P(H_i)D(aH^i)\big).
$$
`traceCasimirOperator_decomposition` proves the formula
$$
 C_G(D)=C_{M_P}(D\circ m)+S_P(D)+2\sum_j D(N_j)D(O_j)
$$
for the trace Casimirs of `RegularTraceContraction`. The order places
positive nilradical operators first, so an evaluation vanishing on their
images kills the last summand.

The proof constructs a resolution of the identity for the regular trace
pairing. It combines the zero Levi and split dual sums with the two ordered
nilradical sums. Orthogonality follows from the involution trace form,
invariance of regular trace under the involution, and the trace condition
defining the zero Levi Lie algebra. The resolution is additive and acts
as the identity on each of the four pieces. These span by
`leviNilradicalDecomposition` and `leviInclusion_eq_split_add_zero`.

Applying the resolution to the Levi vector $\sum_j[N_j,O_j]$ gives
`nilCasimirBracket_eq_sum`, identifying it with $\sum_i2\rho_P(H_i)aH^i$
by `nilCasimirBracket_pair`. Contracting $(X,Y)\mapsto D(X)D(Y)$ using the
same resolution gives both orders of the nilradical factors. Replacing
$D(O_j)D(N_j)$ by $D(N_j)D(O_j)-D([N_j,O_j])$ yields the asserted
linear correction.
