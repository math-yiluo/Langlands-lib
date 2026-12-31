# Signed support for one Levi root

`DiagramAmbient.SignedRoot ε j` asks for one absolute root whose restriction is the barred root `j` and whose orbit norm at `ε` equals its prescribed sign. The full equality of twisted centralizer root sets implies this condition at every root.

The implication needed for the inertia character in Waldspurger §5.4 works one Levi root at a time. In `DiagramLeviRoots.matched_of_signed`, take a chart with folding and the first root equality at `ε`. If the dual parameter is trivial on a Levi coroot, a signed witness just at its image under `idx` suffices to produce a matching root. The point can have coefficients in a different field from the chart.

The proof adapts the forward direction of `DiagramFolding.neutral_iff` in `DiagramNeutral`. If the restriction has a half root, the sign is negative. The period formula identifies the two norm characters, and the double formula for coroots gives a first root equal to twice the norm character of the indivisible restriction. For a single restriction the sign is positive. The single formula gives dual norm one in the nonmultipliable case and square one in the multipliable case. In the latter case dual norm one gives the doubled character, while dual norm minus one gives the original character. Each first root obtained this way restricts to a positive multiple of the barred root. Uniqueness on the ray identifies its barred index. Finally `DiagramLeviRoots.mate_index` and injectivity of `idx` give the match.

This is an internal localization of the root comparison to the support of the Levi. It uses no signed witnesses outside the specified root.
