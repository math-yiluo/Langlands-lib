# Graded operators under smooth induction

This is an internal lemma for the component trace comparison of opposite
induction in the setting of AGIKMS, Appendix B. The input in that application
is a filtration of a Jacquet module with its parabolic action, including the
normalizing character. The argument works for smooth induction of any smooth
complex representation $A$ of a closed subgroup $P$ of a Hausdorff
topological group $G$ with compact open subgroups cofinal among open subgroups.

For a filtration $A_0=0\subseteq \cdots\subseteq A_n=A$,
`InducedGrades.filtration` requires $f(x)\in A_i$ for all $x$ at step $i$.
Right translations preserve this condition. A section in step $i+1$ can be
regarded as a smooth section with values in $A_{i+1}$ using the same open
stabilizer. `project` sends it pointwise to $A_{i+1}/A_i$. The kernel is
step $i$, by testing the quotient map at every $x$. Surjectivity follows
from `smoothInductionSurjectivity` applied to the upper step and its quotient,
which inherit smoothness. Forgetting the subtype on a lifted section gives
a lift in the required step. Thus `equiv` identifies the successive quotient
with the smooth induction of $A_{i+1}/A_i$.

Suppose that the operator $T$ has the formula
$(Tf)(x)=B(f(\theta(x)))$ and $B$ preserves the steps. Then $T$ preserves
the induced filtration. Lifting a vector through the actual quotient map
and using `equiv_projection` gives `equiv_action` with the same formula and
$B$ replaced by its endomorphism on the coefficient quotient.

`Exchanged.of_induced` lifts a $P$-equivariant idempotent $e$ satisfying
$eB=B(1-e)$ by applying it to the values and transporting along the supplied
equivalence. The resulting idempotent satisfies the same relation with $T$.
`InducedGrades.orbitFiltration` combines this fact on the exchanged grades
with supplied identifications of the induced fixed grades that respect the
pointwise action. It leaves the construction of the coefficient filtration
and the fixed identifications as hypotheses.
