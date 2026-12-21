# Outside levels for the quarter turn and transvection

Let $G=\mathrm{SL}_2\times\mathrm{SL}_2$ over a number field $F$.
For the outside choices in Arthur, *A stable trace formula II*, §1,
take `splitLevels` to be $G(\mathcal O_v)$ at each finite place
and the full group at infinity. The archimedean entries serve only to
give a family on all places. We include infinity in $S$ whenever
compact containment outside $S$ is needed.

The split product model is reductive, so every finite entry is
hyperspecial and hence compact. The adelic projection of a rational
section at $v$ agrees with scalar extension to $F_v$ by composition
of the underlying algebra maps. The integral model calculation for
$c$, $u$ and $\gamma$ therefore puts all three local sections in the
chosen subgroups. The identity conjugates $c$ into these levels and
also gives an upstairs choice for the identity quotient. At each
place outside $S$ the level subgroup itself witnesses boundedness.

## Specialization over the rationals

Assume `CentralizerStatement`. Each central rational cocharacter of
the neutral centralizer of $c$ transports to a central cocharacter of
the norm-one torus times the second special linear group. By the
cocharacter clause of the statement it is zero there, hence also in
the neutral centralizer. This gives ellipticity. Thus the invariant
weight equals one. For $S$ containing `essentialPlaces ℚ` (infinity
and the dyadic places) the stable indicator also equals one. The
stable weight reduces to the product of the ambient Tamagawa factor
and the inverse descendant factor in (1.7), with both choices retained.

`descendantShear` transports the point $(1,u_2)$ of the centralizer
model back along the isomorphism to the inverse image of the neutral
centralizer. Its image in $G$ is $u$. Naturality of local sections
and the intersection formula (1.5) give membership in the descendant
level at every place for the identity conjugator.

Finally, `descendant_hyperspecial` assumes `JordanStatement`,
`DiscriminantStatement` and `DescendantLevelsStatement`. The first
gives semisimplicity of $c$ and the second gives admissibility when
$S$ contains `essentialPlaces ℚ`. Applying the third to the identity
quotient and the identity conjugator gives hyperspeciality of the
induced levels away from $S$. The place condition here concerns
this local calculation. Further finite sets required by coefficient
identities may be included in $S$.
