# Dual points in matching coordinates

Let $T$ split over a Galois extension $E/F$ inside a separable closure
$K$. Take an equivariant identification of the matching cocharacter
lattice $Y$ with $X_*(T_E)$ and write $e$ for its extension to $K$.
`LieTorusTwist.dualEquiv` identifies the fixed dual points in these
coordinates with the geometric fixed dual points of $T$. It depends only
on the lattice data, so it can be used to choose the character of a Lie
orbit factor.

The point corresponding to $\kappa$ is $s=\kappa\circ e^{-1}$. The proof
uses `towerExtension_galois` to transport the action through $e$. For
the converse, surjectivity of restriction to $E$ allows every finite
Galois action to be tested over $K$. `dualEquiv_eq_iff` characterizes the
result by the equalities $s(e(y))=\kappa(y)$ for all $y$. In particular,
`LieMatchingChart.dualPoint` proves that the pullback used in the inertia
calculation recovers $\kappa$ exactly.

## Character convention

The pairing `descendedTate` of [DescendedTorusPairing](DescendedTorusPairing.md)
is positive on the projected dual point. The character
[lieTorusCharacter](LieTorusCharacter.md) inverts the pairing on the
same transporter class. Since the pairing is multiplicative in its dual
argument, `lieTorusCharacter_inv` gives
$$\operatorname{lieTorusCharacter}(s^{-1})=\operatorname{descendedTate}(s).$$
`LieTorusTwist.lie_character` uses this equality and `dualEquiv_eq_iff` to
compare the two characters given the values on matching cocharacters.
This is the character equality needed in `CharacterDiagram.lie_character`
when its projected point has those values and its pairing is `descendedTate`.
The calculation leaves the projection and the adjointness of the torus
pairings as separate identifications.
