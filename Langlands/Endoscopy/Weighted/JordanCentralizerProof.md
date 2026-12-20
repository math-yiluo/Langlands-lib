# From the logarithm criterion to equality of neutral subgroups

`jordanCentralizer` proves [`JordanCentralizerStatement`](JordanCentralizer.md)
by applying `jordanCentralizerOfLogarithm` to `jordanLogarithm`. The latter
identifies the adjoint stabilizer in $D(F)$ with the inverse image of the
twisted centralizer and gives the closed immersion of $D$ into $G$.
The identification of neutral subgroups holds without a connectedness
assumption on the full Lie centralizer. The last assertion about the full
stabilizer on rational points uses that assumption.

`jordanCentralizerOfLogarithm` derives `JordanCentralizerStatement` from
`JordanLogarithmStatement`. It gives the identification used at the
start of the proof on p. 145 of Waldspurger, *À propos du lemme
fondamental pondéré tordu*.

The fixed group $A$ of the action of $\delta$ and the Lie centralizer $C$
of $Y$ in $D$ have closed representatives. Cartier smoothness applies
in characteristic zero. On rational points the fixed group condition is
an equality of sections. For $C$ we pass to the coefficient test at $F$
using `sectionsCoeffEquiv`. The scalar extension of $Y$ to $F$ is $Y$
itself, so the test for membership in $C$ is exactly adjoint stabilization.

Two uses of density convert rational point tests into statements about
group schemes. First, if a smooth connected affine subgroup has all its
rational points in a closed subgroup, the corresponding inclusion of
subgroup functors holds by `range_le_of_localField_points`. The resulting
homomorphism factors through the identity component of the latter subgroup
by connectedness. Second, if the points of a smooth connected affine group
are mapped to fixed points of an automorphism, the same argument with a
closed fixed group representative shows that the whole morphism is fixed.
Then `IsConnectedFixed.exists_eq_of_connected` lifts the images of its
rational points to the given neutral representative.

By `twistedJordan`, every point of $A^0(F)$ fixes $\xi$. Applying the
second argument lifts it to $D(F)$. The logarithm criterion makes that
lift a stabilizer point, hence a point of $C$. The first argument now
places $A^0$ in the image of $C^0$. In the reverse direction the same
criterion sends $C^0(F)$ into $A(F)$, and the first argument places
$C^0$ in $A^0$. If $C$ is connected, its identity morphism factors through
$C^0$, so the equality evaluated at $F$ gives the full stabilizer formula.
