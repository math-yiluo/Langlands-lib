# Two distinguished lines at an ordinary auxiliary place

In Arthur, *The Endoscopic Classification of Representations*,
Proposition 7.2.1(iii)(a), p. 397, the individual generic parents at
the auxiliary places have constituents of dimension one and two with
tame ramification. On pp. 398–400 the choice (7.2.6) distinguishes
an odd-dimensional parent by changing its unramified line. The
rank-one parents are particularly important because they have no
two-dimensional constituents to distinguish them.

`LateMarksStatement` gives a variant for the sufficient condition
`PacketTable.SimpleLifts.Places.isolated`. It permits two designated
rank-one parents to stand apart from all other lines at the same place.
It uses the freedom to prescribe a **ramified** quadratic character for
a rank-one parent, whose whole generic character is its determinant.
This differs from (7.2.6) and respects the tameness required in (iii)(a).
There is no change of this kind in any higher rank.

Let $K$ be totally real, $u$ a finite place and $V$ a nonempty finite
set of odd residue characteristic places away from $u$. Each index $j$
in a finite family has positive rank $m_j$ and a specified orthogonal
or alternating type. Prescribe characters of square one at $u$ and on
the infinite factor. An alternating index must have even rank and both
prescriptions trivial. Fix a first index and choose a second index for
each $v\in V$, allowing repetitions.

At $v$ choose a nontrivial unramified quadratic character $\varepsilon$
and a ramified tame quadratic character $\rho$. `Late.Marks.line` gives
the first index $\varepsilon$ if it has rank one. A different second
index of rank one gets $\rho$. All remaining values are trivial.
For larger odd orthogonal ranks this is the trivial extra line. For even
ranks the value one is a factor in the formula, with no extra constituent.
`Late.Marks.det` gives each orthogonal index the product of its line
value and $\varepsilon^{\lfloor m_j/2\rfloor}$, as for planes each of
determinant $\varepsilon$. Alternating indices get determinant one.

The conclusion gives these local choices and global Hecke characters of
square one realizing all prescriptions. Each designated rank-one
component is nontrivial and distinct from every other line value.
Alternating determinants are globally trivial, and rank-two orthogonal
determinants are globally nontrivial. Outside $\{u\}\cup V$ the characters
are tame, trivial at dyadic places, and at most one index ramifies at
each place.

The construction uses separation in the local square quotient, a
nonsquare residue unit and the simultaneous prescription of
`LateSignsStatement`. It supplies determinant characters. To use the
isolation criterion one must also realize the higher-rank constituents,
identify the line characters under local reciprocity, and arrange enough
places for the required pairs. The statement makes no assertion about
the resulting packets or the existence of higher-rank cuspidal lifts.
