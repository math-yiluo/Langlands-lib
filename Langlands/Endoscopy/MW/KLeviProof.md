# Proof of the component condition for K-Levi spaces

`kLevi` proves `KLeviStatement`, following the definition of the real
support in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, volume 1, I.3.5, pp. 63–65.

The frame composition law and injectivity imply that the diagonal frame
is the identity. Composing comparisons corrected by $g$ and $h$ gives the
correction $g\phi_{ij}(h)$ by naturality. Taking $h=\phi_{ji}(g^{-1})$
gives the inverse. Applied to the two subgroup functors these formulas
prove reflexivity, symmetry and transitivity of `SamePairClass`.

`adjustedSpace_action` calculates conjugation by the corrected space
point. The shift intertwining equation cancels the twist, leaving the
corrected group image of the original conjugate. This identity commutes
with pullback. On each further test the group map is surjective, so the
normalizer tests are equivalent in both directions. Applying this to
the parabolic and Levi, then taking their intersection, gives
`matches_spaces`.

`matching_origin` uses `parabolicDescent` twice. A rational origin supplies
a geometric parabolic point, its image under the inverse comparison is
a geometric parabolic point on the second component, and descent gives
a rational origin there. Choose such a pair with origin at every index
in `pairSupport`, retaining the specified one at the initial index.
Symmetry and transitivity give coherence, and transitivity also gives
exhaustiveness. Finally, coherence gives the reverse inclusion to
exhaustiveness for any presentation and any retained base index.
