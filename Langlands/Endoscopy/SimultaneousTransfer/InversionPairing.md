# The split pairing in the factor for inversion

For a finite extension $F$ of $\mathbf Q_p$ and a quadratic Weil graph
$H$, `Inversion.bifactor F H` computes the relative transfer factor on
$F^\times$ for the inversion twist of the split multiplicative group.
It uses the [two-term complexes](../Principal/TorusComplex.md) and the
[relative factor](Bifactor.md) of the general construction. The formula
is derived from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.2.1–2, pp. 28–33, especially the inverse
pairing on p. 32. The [inversion calculation](Inversion.md) explains
the choice of the complexes and representatives. The Lean development
starts in those coordinates.

## Pairing of the two complexes

The simply connected derived group is trivial. Multiplication identifies
the quotient of the two copies of the torus by the antidiagonal with one
copy of the torus. Thus the complexes in degrees zero and one are
$[1\to\bar F^\times]$ with the field action of the Galois group and
$[\mathbf C^\times\to 1]$ with the trivial Weil action. For cycles
$(1,z)$ and $(g,1)$, `SplitPairing.pairing` evaluates $g(w)$ where
$w$ maps to the rational unit $z$ by geometric reciprocity.

`descends` uses the geometric cycle equation to see that every Galois
automorphism fixes $z$. The fixed-field theorem then gives a scalar in
$F$, necessarily nonzero. The embedding `bar` is injective on units.
The dual cycle equation and continuity give a continuous character of
$W_F$. As in [the graph construction](InversionWeil.md), this character
factors through the Weil abelianization. `transport_eq` and `pairing_apply`
show that every lift gives the same value. The chosen inverse of `bar`
off its range has no effect on cycles.

For multiplication in the geometric argument, descend the two units,
multiply in $F^\times$ and use multiplicativity of the transported
character. Multiplication in the dual argument is pointwise. The second
component of every geometric boundary is one, and the first component
of every dual boundary is the constant character one. These computations
prove both changes of representative for the pairing on all cycles.

## Normalization of the row

Write $g$ for the character with graph $H$ and $\chi$ for the character
of square classes given by `weilDatumEquiv F H`. For the two matching
points $x,y$, `pairedCycles` uses the ratio $x/y$ on the geometric side
and $g^{-1}$ on the dual side. In `deltaImp_eq` the inverse in the
relative factor cancels this latter inverse. Membership of $(g(w),w)$
in $H$ gives $\chi([x/y])$ at any lift of $x/y$. The empty root product
is one by `deltaII_eq`. Hence

$$ \Delta(x,y)=\chi([x/y])=\chi([x])\chi([y])^{-1}. $$

`transitive` proves the cocycle identity for the pairing contribution.
`isFactor` proves the ratio condition for `normalizedFactor`, whose
underlying complex value is exactly `factor χ x`. Setting $y=1$ proves
`normalized_unique` for every factor with value one at the identity.
The discriminant normalization of the orbital integral is separate.
