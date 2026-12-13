# Abelian weights and tempered trace vanishing

Let $f$ be a Schwartz–Bruhat test and $p$ a locally constant map. The test
`abelianWeight hp w f` has values $w(p(x)) f(x)$. The image under $p$ of the
compact support of $f$ is finite, and the fibers are clopen. Cutting $f$ into
these fibers shows that any distribution on this weighted test is a finite
linear combination of the values of $w$ with coefficients independent of $w$.

Suppose $G$ is a totally disconnected locally compact Hausdorff group with
Borel Haar measure and $p$ is a locally constant homomorphism to an abelian
group $A$. If every irreducible admissible tempered character vanishes on
$f$, the same holds for the weighted test, for every function $w:A\to\mathbb C$.
Indeed, for each unitary character $u$ of $A$ the weight $u\circ p$ amounts
to twisting the representation by a unitary character with open kernel
(`Character.distribution_twist_weightedTest`). This preserves irreducibility,
admissibility and temperedness modulo the center. The finite expansion above
and `Induction.linearCombination_eq_zero_of_unitary` give the assertion for
arbitrary $w$. In particular the property can be localized to any fiber.

`KPTemperedTraceVanishing.essentiallyTempered` applies this result to a smooth
character $\chi$ making an irreducible admissible representation tempered.
The weight $z\mapsto z^{-1}$ cancels the twist. For a second countable group,
`KPTemperedTraceVanishing.essentiallySquareIntegrable` applies the result to
an irreducible admissible smooth representation which becomes square integrable
modulo the center after a smooth twist for the chosen Haar measure on the
central quotient. This uses `isTemperedModCenter_of_squareIntegrable` followed
by `isTemperedModCenter_iff_haar` to obtain temperedness for every normalization.
