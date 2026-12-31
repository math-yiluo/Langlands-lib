# Proof of the local operator criterion

`dihedralInterpolation` proves `DihedralInterpolationStatement` for the
local interpolation step of the split type (a) comparison. Fix a place and
write $I$ for its finite set of labels. For each $i\in I$ the data of
`Dihedral.PacketTest` give an irreducible representation $\pi_i$ and a
trace-class operator $T_i(q)$ on its Hilbert space for every local test $q$.
All labels use the same test space and Haar measure. The condition
`Dihedral.PacketTest.Separates` asks at each place for a test for each
$a\in I$ with trace one at $a$ and zero at every other label.

A continuous linear equivalence $E$ intertwining $\pi_i$ and $\pi_j$
commutes with the vectorwise integral, so $T_j(q)=E T_i(q)E^{-1}$.
Rectangular trace cyclicity gives equal traces on equivalent labels.
The separating tests therefore force pairwise inequivalence, and a test
of trace one acts by a nonzero operator.

Conversely, assume the representations are unitary and pairwise inequivalent,
each admits a test acting by a nonzero operator, and the family satisfies
`TestAction.ClosedUnderProducts`.
Integration and trace-class linearity make the map
$\Phi(q)=(\operatorname{tr} T_i(q))_{i\in I}$ complex linear. Suppose
$\sum_i c_i\Phi(q)_i=0$ for every test $q$. Fix a label $a$ and choose a
test $p$ with $T_a(p)\ne 0$. This choice may depend on $a$. Put $A_i=T_i(p)$.
For each group element $g$, the product closure hypothesis supplies a
single test $q$ with $T_i(q)=A_i\pi_i(g)A_i^*$ for every $i$. Applying
the relation to this common test and rotating the trace gives

$$
 \sum_i \operatorname{tr}\bigl(\pi_i(g)B_i\bigr)=0,
 \qquad B_i=c_i A_i^* A_i.
$$

Each $B_i$ is trace class because $A_i$ is trace class and $A_i^*$ is bounded.
The unitary trace separation theorem
`HilbertRepresentation.operatorTrace_comp_eq_zero_of_sum_eq_zero` gives
$\operatorname{tr}(\pi_a(g)B_a)=0$ for every $g$. By `unitaryTraceDetection`,
$B_a=0$. Since $A_a^*A_a\ne 0$, we get $c_a=0$.

If the coordinate vector at $a$ were outside the range of $\Phi$, a
linear functional on the space of lists would vanish on the range and
be nonzero on that vector. Writing $\delta_i$ for the coordinate vectors, expand
$\Phi(q)=\sum_i\Phi(q)_i\delta_i$. Applying the functional $\ell$ to this
expansion gives the relation above with $c_i=\ell(\delta_i)$. This contradicts
$\ell(\delta_a)\ne 0$. Thus $\delta_a$ lies in the range, and any preimage
is the desired local test.
