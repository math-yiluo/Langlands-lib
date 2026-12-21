# Evaluation and components of the fixed matrix centres

`Langlands.Stabilization.Coefficient.fixedCoordinates` proves
[`FixedCoordinatesStatement`](FixedCoordinates.md) for every
[global realization](Global.md). The proof uses the evaluation topology on
characters and the matrix subgroup topology on each of `fixedG`, `fixedH`
and `kappaG`.

## From lifts to fixed characters

Let $B$ be either of the two extension groups and $Y$ its dual group,
embedded by $y\mapsto(y,1)$. Write $Z$ for the centre of $Y$, $M$ for its
character module and $E$ for the evaluation isomorphism on $Z$. An element
of $Y$ centralizing $B$ already lies in $Z$, since $(y,1)\in B$ for every
$y\in Y$. The section in `D.split` gives lifts of every $w\in W$ in the
endoscopic group and hence, by `D.le`, in the ambient group as well.

For every Galois element $\sigma$, the coset $\sigma\ker\rho$ is open
and contains $\sigma$. Density of the projection $p$ gives a $w$ with
$p(w)$ in this coset. Thus `actionLift` finds $b\in B$ with
$\rho(p(b_2))=\rho(\sigma)$. For $z\in Z$, `CentreModel.action` gives
\[
 E(b_1zb_1^{-1})(\rho(p(b_2))m)=E(z)(m).
\]
If $z$ centralizes every lift, this proves Galois invariance of $E(z)$.
Conversely, for a fixed character, substitute $\rho(p(b_2)^{-1})m$ into
the formula. The two characters agree on every $m$, so injectivity of $E$
gives $b_1zb_1^{-1}=z$. This proves `centralizes_iff` and supplies both
fixed-centre comparisons in `fixedCentreCoordinates`.

## The identity component and the twist

For the ambient centre write $P=M_\Gamma$, $T=P_{\rm tors}$ and
$q:M\twoheadrightarrow X=P/T$ for `splitMap`. By
[`componentDuality`](../../Endoscopy/LocalDuality/ComponentsProof.md),
the component of a fixed character is detected by the restriction of its
descent to $P$ to the subgroup $T$. Consequently the fixed character lies
in the identity component exactly when this restriction is trivial. In
`connected_iff_factor` the triviality lets the descended character factor
through $P/T$ by the quotient universal property, applied to the associated
integral linear map into the additive form of $\mathbb C^\times$. Conversely,
each $t\in T$ lifts to an $m\in M$ with $q(m)=0$, so any pullback along $q$
is trivial on $T$. The fixed-centre isomorphism carries the identity component
onto the identity component by continuity in both directions. Hence
`neutral_iff` identifies the matrices in `neutral (fixedG L)` with precisely
the pullbacks $E(z)=\chi\circ q$.

For such a matrix, `GlobalData.twist` and `GlobalData.descends` give
\[
 E(\widehat\theta z\widehat\theta^{-1})(m)=\chi(\theta(q(m))).
\]
By surjectivity of $q$ and injectivity of $E$, commuting with the matrix
twist is equivalent to $\chi\circ\theta=\chi$. This implies invariance under
$\theta^{-1}$ by substitution and then under all integral powers by induction.
The converse uses the power one. Thus `kappaCoordinates` obtains exactly the
characters in [`Kappa`](Kappa.md) on $X$.

## Continuity, recovery and component orders

`coordinatesOfSurjective` treats all three comparisons together. Use the
identity on $M$ for each fixed centre and $q$ as above for $\kappa_G$. The map
from the indicated fixed characters to matrices is
$\chi\mapsto E^{-1}(\chi\circ q)$. Surjectivity of $q$ makes this injective,
and the membership descriptions above give its image. Its inverse is the
required evaluation map, so applying the displayed map recovers the original
matrix. Continuity into the centre follows because the coordinate at $m$ is
evaluation at $q(m)$ and these coordinates induce the topology. In the other
direction, lift a given $x$ to any $m$ with $q(m)=x$. The coordinate at $x$
of the inverse is the continuous function $z\mapsto E(z)(m)$.

Finally `map_connected` transports the identity component under each
topological group isomorphism. Its index is preserved by the underlying group
isomorphism and equals the cardinality of the quotient on the character side.
The two centre modules are finitely generated, and so is $X$ as a quotient of
the ambient coinvariants. Applying `componentDuality` to both Galois actions
and to `twistPowers` on $X$ gives finiteness of all three quotients. Each
contains the identity class, giving the three strict inequalities in `orders`.
