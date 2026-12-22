# Fixed centers and real flats

Halleck-Dubé, arXiv:2611.26750v1, Definition 14.18 (pp. 127–128) and
Lemma 16.14 (p. 154), motivates the following criterion for recognizing
elliptic cuts in the splitting formula. It connects the integral equations
of `CenterLattices` with the real metric in `RealCoroots`.

For a subgroup $A$ of a finite free lattice $X$, `rationalRelations A` is
the span of $1\otimes A$ in $\mathbb Q\otimes X$. Write $K_A$ for the
annihilator of $A$ in the complex dual torus. `annihilator_relIndex_iff`
proves that $[K_B:K_A\cap K_B]$ is finite exactly when the rational span
of $A$ lies in that of $B$. For necessity, exponentiate each rational
linear functional killing $B$ along the real axis. Raising this character
to the index kills $A$, so the functional vanishes on $A$. Duality gives
the inclusion. Conversely, clearing denominators puts $A$ inside the
saturation of $B$. The annihilator of that saturation has finite index
in $K_B$ by `annihilatorQuotient` and lies in $K_A$.

`InvariantFrame.center_relIndex_iff` applies the criterion to two root
subsets and two actions on the same datum, with one frame invariant for
both. Scalar extension to the reals reflects inclusion. The two extended
relation spaces identify with the orthogonal complements of the fixed
flats, so the criterion is reverse inclusion of flats. When the first
center lies in the second, the opposite relative index is one.
`InvariantFrame.center_index_iff` therefore tests finite index by equality
of the two flats. It preserves the distinction between finite index and
index one for the original integral centers.
