# Weighted descent and its restricted bases from integral root coordinates

`LeviRootCoordinates.Row` uses a single Euclidean root arrangement for the
ordinary weighted forms and their signed logarithmic coefficients. This is
a derived construction for Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.7 (9)–(11), pp. 202–203, II.3.1–2, pp. 276
and 281–282, and the unit descent formula II.4.1(1), p. 301.

## Ordinary row

Write $M$ for the bottom index and $V_B$ for `D.relative B`. Start with
`LeviRootCoordinates` on a finite join semilattice with bottom and top.
A `Row` supplies generators, target test spaces, linear induction maps,
ordinary forms and the equality of their values at the bottom under
induction. It gives each distribution a finite indexed family of characters
from `C.characters` and real scalars. The family may depend on the distribution.

`descent` constructs `WeightedDescent` with top the maximum index and the
coefficients from `C.coefficient`. The rank is positive on the strict terms
because $V_B=0$ would imply $B=M$. The diagram is definitionally the one
in `LeviRootDiagram`. `model` exposes its ambient type to type class search.
`flatData` uses the same induction and ordinary forms, the original joins,
and identity equivalences on terms and partners. In particular the determinant
multipliers agree definitionally with the ones for the Euclidean spaces.

## Restricting the list

`InLevi` retains the indices whose vectors belong to $V_R$. `original` proves
that the coefficient at $B\le R$ can be evaluated with this shorter list.
By `BasisRestriction.signedBasis` the coefficient is an ordered moment, with
weights set to zero outside $V_B$. Apply `groupMoment` to the inclusion of
the shorter list in the original one. Each index in $V_B$ has one preimage
by $V_B\subseteq V_R$, and the other indices have zero total weight. The
bottom coefficient is one by the empty determinant and product conventions.

For $D.d(R,L,B)\ne0$, a character of `C.roots B` has nonzero projection to
$V_L^\perp$. Otherwise its vector would lie in $V_B\cap V_L=0$, and
faithfulness would make the character trivial. Consequently `avoid` reduces
the character condition on every partner to a single hypothesis on the full
set of characters with nonzero projection. The hypothesis identifies each
such evaluation along the center map with evaluation at a root of the
induced family.

## Induced bases

Fix a nonarchimedean local field, a shift, a distribution and an induced
family `Q` at $L$. For the list at $R$, `Images` supplies a finite target list,
a map $q$ to it, target characters $\psi_j$, a linear realization $y_j$ of
those characters, and scalars $d_j$. The vector at $q(i)$ must be the
projection of $x_i$ to $V_L^\perp$. For nonzero vectors the target character
must belong to `Q.roots` and the two evaluations must agree along `Q.t` on
the image of $q$. A zero vector can represent restrictions killed by projection.
Each basis in $V_R\cap V_L^\perp$ selected from the target list has only
nonzero vectors. Their independence implies independence of the characters.
This supplies `permitted` and hence the signed basis sum `induced`.

In characteristic zero, `Images.restricted` constructs
`WeightedDescent.RestrictedBases` for that sum, assuming
`TwistedRootRestrictionStatement` and the corresponding `CentralizerRootData`.
The first conclusion of the statement computes $d_j y_j$ as the sum of the
projections of $c_i x_i$ over $q(i)=j$. `hasFlats` supplies the spans of
the selected vectors. Every contributing partner satisfies $B\le R$, so
`original` identifies the source coefficient. The target equality holds by
construction. The realization of the orbital data, the character comparison,
and the centralizer and pole comparisons remain geometric inputs.
