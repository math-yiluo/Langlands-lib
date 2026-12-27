# Recovery on the whole occurrence quotient

Let $X$ range over the oriented Hilbert representation classes for the fixed real orthogonal section and Cartan frame, and let $i$ range over the special occurrence quotient $\Omega$ defined by orthogonal blocks. Fix a discrete presentation, oriented placement, rotation model and chamber-ordered presentation $S$ of the centralizer. `Frame.rotationPairing` assigns to $X$ the additive character

$$
    p_X = S.\mathrm{label}(\mathrm{spectralSigns}(X))
$$

for these blocks. This is the pairing of `rotationPacket` at the spectral indexing, so `rotationPairing_injective` follows from its injectivity theorem. The Haar measure is on the norm-one subgroup `R.zeroGroup`. Under `hc` and `ht`, `Frame.compact_zeroGroup` identifies this subgroup with the whole group. The preconnectedness hypothesis concerns the compact Cartan subgroup.

For a strong rotation with invariant `hb`, denote `hb.quotientSum` by $D(i)$, and write $q$ for `identityComponentCartanNumeratorSign P P hc`. At a Cartan lift $t$, `componentCharacter_quotientSum` gives

$$
   \sum_X p_X(i)\,\Theta_X(t)=qD(i).
$$

Indeed, take a marking, express $D$ by `quotientSum_marked`, and evaluate the marked alternant by `weightedCharacter_of_rotationLift`. The determinant sums are defined without assuming that every smaller group has a given trace realization.

`rotationPairing_iff` shows that the same identities for all the indicated rotations and lifts hold with complex numbers $c(X,i)$ exactly when $c(X,i)=p_X(i)$ everywhere. For each fixed $i$, use every strong Cartan element as a lift of its own rotation, with the original marking and trivial invariant. This gives equality of the weighted characters on the strong set. The separation theorem `weightedCharacter_strong_iff` gives equality of the whole column. In particular, there is no character assumption on the proposed rows of $c$.

`quotientSum_inversion` substitutes the geometric formula in `componentCharacter_inversion`, recovering the individual value

$$
   \Theta_X(t)=2^{-m}\sum_{i\in\Omega}p_X(i)\,qD(i).
$$

For blocks indexed by a finite ordinal, `rotationPairing_of_assignments` gives a second sufficient criterion for equality of coefficient arrays. For each $i$, choose one centralizer element projecting to it, two smaller traces satisfying `IsClassTrace`, and the two-block assignment identity for the proposed column at all strong rotations and lifts. Apply `comparison_iff` at that lift. This criterion assumes the indicated character identities and trace realizations. The recovery results are derived from the rotation computations and do not assert identification with a Whittaker-normalized packet.
