# Detecting the determinant action on generators

This is an internal criterion for the [determinant action](../Classification/GeneralStep.md)
in the conventions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§1.6, especially Remark 1.6.2(1). It uses the [component trace
law](../ECR/DeterminantTests.md) for the twist of an irreducible.

Write $q$ for the map from the occurrence space to the full component
quotient, $d$ for the determinant involution on irreducibles and $L$ for
the paired packet. `GeneratorVanish` tests just $s=0$ and the coordinate
vectors $s=e_j$. It asks that the distribution at $s+s_\psi$ vanish on
tests supported on the component $\det(s)+1$. The Arthur shift in the
distribution cancels the shift in this argument, leaving the packet
weights evaluated at $q(s)$.

## Recovering the permutation

Assume independence of the irreducible characters, splitting of tests by
component and multiplicity one. Put $v=L.\mathrm{packetVector}(q(s))$.
On the designated component twisting multiplies the character of $v$ by
$(-1)^{\det(s)}$. On the other component its character vanishes by the
hypothesis and so does the twisted character. Splitting arbitrary tests
and using independence gives the formal identity

$$d_*v=(-1)^{\det(s)}v.$$

Involutivity gives $v(d\pi)=(-1)^{\det(s)}v(\pi)$ by evaluation at $\pi$.
At zero the coefficient on each packet label is one. Hence the twist of
each label occurs, and multiplicity one singles out the new occurrence.
The resulting map is an involution because applying it twice preserves
the label. At each coordinate vector the coefficient identity is exactly
the required law on the two occurrences' pairings. Lean expands an
arbitrary vector as a sum of coordinates and uses additivity of the
determinant and the character laws to extend this rule. This proves
`DetTwist.action_of_generators` without a separate hypothesis on the
central vector or on the surjectivity of the pairing. Conversely,
`PacketAction.generators` specializes the opposite-component vanishing
lemma to the identity operation and cancels the nonzero normalizing index.

## A local packet table

`PacketTable.evenAction_iff_generators` assumes multiplicity one and, in
even orthogonal type, regular Haar measure and the whole identity component
at degree zero. At positive degree the table gives index two, so membership
in the identity subgroup defines the sign character. At degree zero use
the trivial character. The [local spectrum theorem](ResidualSpectrumStatement.md)
supplies independence, test splitting and the twist on the actual models.
Thus `EvenAction` is equivalent to the generator tests in even orthogonal
type. Vanishing on those tests remains a condition to verify in applications.
