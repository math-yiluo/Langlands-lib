# The compact level of a rational Arthur line

`ArthurRationalLevelsStatement` relates the measure in the original
same-Levi integral to the compact orbit test in `ArthurRefinementOrbits`.
It is an internal step for the regular comparisons used with AGIKMS §6.2.

Let $k$ be a nonarchimedean local field with its Borel structure and
additive Haar measure $\mu_0$. Use a rational dynamic parabolic defined by
$\chi$, a `RationalWeyl.CompactModel` with compact open subgroup $K$, and
a lift $w$ preserving the Levi. Write $d(w)$ for `inversionDimension`, the
$k$-dimension of the tangent space of the inversion group. Put
$c=\mu_0(\mathcal O_k)$.

`LeviLevelMass` requires right invariance on the same-Levi quotient and
mass $c^{d(w)}$ on the image of the pullback radical at level $K$. If the
compact model has an integral lift, $\chi$ and its conjugate by the
representative lie on the specified torus and the representative belongs
to $K$, there is exactly one such measure on the Borel quotient.

For a fixed `ArthurSection`, `RationalLevel` requires its given measurable
structure to be Borel, its compact subgroup to be $K$, the representative
to belong to $K$ and its measure to satisfy `LeviLevelMass`. Then the radical
is a limit of compact subgroups, Levi projections for cocharacters on the
torus preserve the compact level, and the Weyl measure is calibrated at the
radical level with mass $c^{d(w)}$. For two such sections, possibly on
different groups over the same field and using the same $\mu_0$, equal
inversion dimensions or $c=1$ give `SameLevelMass`.

The existence assertion concerns a measure. The comparison for fixed lines
requires their prescribed measures to use this normalization. The statement
makes no change to the given operators or their scalar normalizers.
