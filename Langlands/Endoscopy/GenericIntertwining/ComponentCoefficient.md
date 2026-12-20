# Transferring the coefficient from one connected constituent

AGIKMS (arXiv:2410.13504v3), §2.1, Lemmas 2.1.4–2.1.6, compare local
coefficients for the even orthogonal group and its special orthogonal
subgroup. `Component.JacquetPair.coefficient` treats the determinant one
comparison with a reflection $\epsilon$ in the Levi and a Weyl representative
in the subgroup commuting with $\epsilon$. The proof uses the change of
variables from the proof of Lemma 2.1.5 directly on the full induction.

`Coordinates` records the constant projection $T$ on a parameter line and
an expansion of the inducing functional
$$
\omega = \omega_1 T + \omega_2 T \pi_z(\epsilon).
$$
`Reflection.coordinates` constructs this data from two conjugate pieces
with constant summand maps. The coefficient functionals are obtained by
restriction along the inclusion and its translate. `act_reflection` and
`Coordinates.transport` use commutation with the Weyl representative to
keep both coefficients on the target and intertwine the new actions with
the same linear map.

A `JacquetPair` supplies the full Jacquet continuation and those attached
to $\omega_1,\omega_2$ on one connected constituent. `JacquetPair.eval`
uses reflection symmetry of the cell to compute the value at zero on a
section $f$ as the sum of the first connected functional on the projection
of $f$ and the second on the projection of the right translate of $f$ by
$\epsilon$. Source and target can use different continuation regions and
compact subgroups containing the reflection.

For `coefficient`, suppose both Weyl operators at zero are given by their
integrals with matching quotient measures, the source Levi is closed and
the connected inducing representation is smooth. Suppose the two connected
identities hold with the same $C$ on this one constituent. Apply `eval` to
$f$ and to $Jf$. Equivariance moves right translation through $J$, and
`project_weyl` intertwines the two operators on both terms. Distributing
$C$ and using the two connected identities gives
$C\Lambda_0(Jf)=\Omega_0(f)$. This is a transfer at parameters where the
Weyl integrals realize the operators. It does not establish existence of
the connected local coefficient or meromorphic continuation of $J$.
