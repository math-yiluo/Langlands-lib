# Classifying oriented spectral classes by real plane signs

Let $s.\mathrm{NO}=2(m+1)$ and let $z$ be the signs of the real planes of a chart. For a signed placement $b$ of the chamber weights, `placementSigns hn z b` lists the signs of the planes on which these weights have been placed, in chamber order. Equivalently this is the pullback $b^*z$ by `planeOrder hn b`. The possible labels form `RotationSigns z`, the sign assignments with the same number of positive planes as $z$.

## Classification

Assume `R.IsConnectedRealPoints`, a compact Cartan with `PreconnectedSpace` and a positive system, a frame with real linearly independent forms, and Haar measure on `R.zeroGroup`. Fix a [rotation model](ProductRealRotationModel.md) identifying this group with the real special orthogonal group compatibly with the frame on the Cartan, and a complexification of the chart. Let an orthogonal section $\varphi$ match a discrete real sum. Fix a chamber $C$ and a move $a$ whose exponent in $C$ belongs to `OrientedSpectrum` for $\varphi$.

For $b$ of the same flip parity as $a$, `placementClass` is the first coordinate of the [class partition](ProductRealClassPartition.md) at $C.\mathrm{exponent}(b)$. The equivalence `Frame.spectralSigns` from `OrientedClasses` to `RotationSigns z` sends this class to $b^*z$. In particular the number of oriented classes is

$$
 \binom{m+1}{\operatorname{positivePlanes}(z)}.
$$

These are equivalence classes defined through discrete occurrence. The labeling is relative to the chamber and the real frame. This calculation does not identify a normalized packet or choose a Whittaker normalization.

## Proof

1. Any assignment of the given signature is obtained by a permutation of the planes. Keep the inversion bits of $a$ to realize it in the required parity. For $b,c$ in that parity, solve $c=\mathrm{moveSubstitution}(p,b)$ by taking the permutation of $c$ times the inverse permutation of $b$ and taking the exclusive or of their inversion bits in the corresponding positions. Multiplicativity of `flips` forces $p$ to be even. Since $c^*z=b^*(p^*z)$, equality $b^*z=c^*z$ is equivalent to existence of such a substitution preserving the plane signs.
2. The [parity parametrization](ProductRealParametrize.md) and class partition give surjectivity of `placementClass`. By `classPartition_eq_iff`, equality of classes means that the two lifted weights are related by a unique real Weyl element. Choose a normalizer representative. By `RotationModel.exists_move` its action on the Cartan is a plane-preserving even move $p$. By [transport on the cover](ProductRealRotationWeyl.md) the translated lift comes from `moveSubstitution p b`. Injectivity of the oriented frequencies and of the parity parametrization identifies this move with $c$.
3. Conversely `RotationModel.exists_normalizer` realizes every such substitution. Transport gives the required equality of lifts, and freeness of the orbit of the first lift gives uniqueness. Thus `placementClass_eq_iff` identifies the fibres of the two surjections. Choosing one placement per class induces the equivalence, whose value on any placement follows from the fibre criterion. The count follows from `card_rotationSigns`.
