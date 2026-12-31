# Proof of transport to the original marked curve

Fix the parameter test $i:Q\to A$ throughout. The input on $X$ uses
$p^*J_0$ and the mark $x$. The output on $X_0$ uses $J_0$, the
parameter over $s\circ i$ and the mark $y=q\circ x$ on underlying schemes.
`rigidifiedCurveChange` keeps the same smooth commutative group over $Q$,
including its multiplication. In `rigidifiedParameterChange`, by comparison,
the curve is fixed and the representing group is pulled back.

For a further test $T\to Q$, paste the cartesian square of the compared curve families with the two successive changes of parameter from $A$ to $Q$ to $T$. The analogous two changes from $A_0$ produce a pullback of the same family along the same map. The resulting isomorphism at $T$ commutes with the projection to $T$ and, by the parameter identity, with the maps to $C_0$.

These maps determine the isomorphism, since the map to $C_0$ determines the projection to $X_0$. Applying this uniqueness to a change of test proves naturality. The compatibility of $p$ with $q$ shows that the projection to $X_0$ agrees with the map through $X$. Hence the isomorphism carries the first mark to the second, as is checked on the two projections of the pullback.

Factor the original marked tests through $C$ by the inverse isomorphism. The calculation of the marks identifies the factored tests with those for the changed parameter and group. The resulting fibre comparison preserves contracted products by `MarkedTests.factor_multiplicative`. Apply `MarkedTests.GroupModel.transfer`, using affineness of $J_0$ after pullback, and form the rigidified representation from the transported model. The group scheme and its smoothness proof come directly from the given representation.
