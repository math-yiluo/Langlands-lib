# Elliptic cuts and the induced Levi interval

This is a root theoretic calculation for the splitting in Halleck-Dubé,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), with the determinant of
Definition 16.7. Fix an induction from $S$ in $M$ and an induced root
datum on a subsystem $R$ containing $S$. Use the same invariant metric
on the common torus. Assume the two base Levis are invariant cuts.

`liftCut` takes the original invariant closure of the union of $M$ with
the ambient images of the induced Levi roots. `flat_liftCut` identifies
its fixed flat with the induced one. Indeed, ellipticity at the base gives
identical fixed flats for $M$ and $S$ by `center_index_iff`. Imposing the
additional root equations in that common space gives the claim, since
invariant closure leaves fixed flats unchanged. This proves order
reflection as well as order preservation.

Restriction intersects the ambient roots with $R$. For `pull_liftCut`,
the lifted set already contains the prescribed roots. For the opposite
inclusion, containment of centers yields containment of flats, which the
induced invariant cut converts to a root inclusion. `present_iff` tests
finite index by equality between the ambient and restricted flats.
Consequently `cutEquiv` identifies the induced interval with exactly the
ambient cuts satisfying `LeviFace.Present`. Its inverse uses an invariant
vector for the original cut, also fixed under the twist because it lies
in the base flat.

If $R$ is admitted at $L$, its ellipticity makes the image of the top
cut equal to $L$. The bottom flats agree as well, so the three relative
spaces entering the determinant agree. `d_liftCut` identifies the two
coefficients for every pair of induced Levis, including the cases of
vanishing determinant.
