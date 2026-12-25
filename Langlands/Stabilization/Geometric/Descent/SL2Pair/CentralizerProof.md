# The quarter-turn centralizer: proof

`centralizer` proves `CentralizerStatement` from
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Centralizer`. Every part
is a specialization of results on the centralizer of a quadratic norm-one
element paired with the identity in $\mathrm{SL}_2\times\mathrm{SL}_2$, at
the parameter $d=-1$ and the element $z=i$ (`imaginaryUnit`, with
coordinates $(0,1)$), followed by the general results on connected full
centralizers in `Descent.ConnectedCentralizer`.

## Coordinates over a ring

`embed_imaginaryUnit` identifies the quarter turn
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ with the matrix
of $i$. Its imaginary coordinate is $1$, a unit in every commutative ring.
The ring part of `Singular.sl2Product` (the proof of
`Singular.SL2ProductStatement`) therefore gives `commute_rotation_iff`: over
every commutative ring $R$ in `Type`, a pair commutes with
$(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right),1)$ exactly when
it is $j(a+bi,y)$ for a unique norm-one $a+bi$ in $R[i]$ and a unique
$y\in\mathrm{SL}_2(R)$.

## Reductivity over ℚ

`group_isConnectedReductive` combines `SpecialLinear.isConnectedReductive`
for each factor with `DirectProduct.isConnectedReductive_tensor`.
`not_isSquare_neg_one` shows that $-1$ is not a square in $\mathbb Q$ (a
rational square is nonnegative); it supplies the nonsquare hypothesis
`Fact (¬ IsSquare (-1 : ℚ))` wherever a result over $\mathbb Q$ below needs
it. Thus $\mathbb Q[i]$ is a quadratic field, finite and separable over
$\mathbb Q$. `WeilGm.normOne_isTorus_of_finite_separable`
makes its norm-one group a torus, connected reductive by
`IsTorus.isConnectedReductive_of_fieldSplitting`; with the second factor,
`DirectProduct.isConnectedReductive_tensor` gives
`model_isConnectedReductive`.

## Representation and central cocharacters

The field part of `Singular.sl2Product` at $\mathbb Q$, $d=-1$ and $z=i$
(the imaginary coordinate $1$ is nonzero) shows that `schemeEmbed (-1) ⊗ₘ 𝟙`,
which is `modelι ℚ`, represents the point centralizer of the section
attached to $(i,1)$. `c_eq_rationalSection` identifies this section with
`c ℚ`; this is `represents`.

`Singular.sl2ProductElliptic` (the proof of
`Singular.SL2ProductEllipticStatement`) at $\mathbb Q$ and $d=-1$ gives
`central_eq_zero`: every central rational cocharacter of `model ℚ` is
trivial.

## The chosen full centralizer

For the given connected reductive structure $h$ on $G$, let $C$ be the
chosen full centralizer of `c ℚ`. Since `modelι ℚ` represents the point
centralizer, `ConnectedCentralizer.reductive` transports connected
reductivity from the model to $C$. The isomorphism $C^\circ\cong M$ is
`ConnectedCentralizer.neutralIso` followed by `ConnectedCentralizer.fullIso`;
its composite with `modelι ℚ` is the identity component inclusion followed
by the inclusion of $C$, which is `neutralι` by definition. The isomorphism
from the inverse image under the identity quotient is
`ConnectedCentralizer.descendantIso`, compatible with the inclusions by
`ConnectedCentralizer.descendantIso_hom_comp`. Since $C$ is connected,
`ConnectedCentralizer.component_card` gives
\[
 |C(\mathbb Q)/C^\circ(\mathbb Q)|=1,\qquad |(C/C^\circ)(\mathbb Q)|=1.
\]
