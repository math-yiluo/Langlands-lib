# Comparing transfer factors on matching lifts

`Weil.lsZPointEquivalence` proves
[`LSZPointEquivalenceStatement`](WeilLSZPointEquivalence.md) over a
nonarchimedean local field $F$ of characteristic zero. Let $z,w$ be the two
[simultaneous z-extensions](WeilZExtension.md) with compatible isomorphisms
$\alpha:H\to J$ and $\beta:H_1\to J_1$. At both levels the equivalence
allows a multiplier in the product of the ambient dual center with the
identity component of the centralizer of the whole target extension.
The comparison includes compatible automorphisms. It uses the given
conjugates of both lifted Weil sections.

The sources are Langlands and Shelstad, *On the definition of transfer
factors* (1987), §1.2(iii), pp. 5–6, and §4.4, pp. 33–34. The lift rule
is applied to the relative factor of §3.7, p. 28. Page numbers refer to
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Image and regularity

`PointTransport.image_iff` transports the image relation of §1.3, pp. 6–7.
For a witness at $\alpha(a)$, compose the endoscopic torus inclusion with
$\alpha^{-1}$. [`PointTransport.admissible` and `pull_point`](WeilPointCoordinates.md)
give admissibility and the point equation at $a$. Composing with $\alpha$
gives the reverse implication, since subsequent pullback cancels that
composition. The proof keeps the torus point and the conjugator on the
ambient side. `ls_identify_map` identifies ambient pinnings so the
cocharacter maps can be compared in one codomain.

* Downstairs the projection of $\beta(h)$ is $\alpha(p_H(h))$. Apply
  `image_iff` with $\alpha$ and the identity twist. The same strongly
  regular element of $G(F)$ witnesses projected strong regularity on
  either side.
* Upstairs apply `image_iff` with $\beta$ and the common lifted twist.
  The projection to $G'$ is the same. Thus every $t\in G'_1(F)$ is a
  matching lift for $(h,g)$ exactly when it is one for $(\beta(h),g)$.

These arguments use the given torus compatibilities directly. The
downstairs equivalence and the lift of the conjugating matrix are among
the hypotheses, but no further calculation with them is needed.

## Relative values

For existing evaluations with matched reference $(h',g')$ and common
absolute value, the conclusion is
$$
  \Delta_z(h,g;h',g')=\Delta_w(\beta(h),g;\beta(h'),g').
$$
If the first pair matches, choose a matching lift $t$ and use a reference
lift $t'$ from the witness for $z$. Both lifts work for $w$ as well.
[`ZTransferData.at_lifts`](WeilZRelativeProof.md) evaluates each witness
at $t,t'$, which are strongly regular by [`regular_lift`](WeilZRegular.md).
Keep the two cochains separate when identifying the lifted twists. After
identifying the pinnings, lattice maps, pairing family and reciprocity
maps, and rewriting both sections as conjugates, the inner-form part of
[`lsPointEquivalence`](WeilLSPointEquivalenceProof.md) applies with the
upstairs equivalence and $\beta$.

If the first pair has no matching lift, the equivalence of the lift tests
rules out a match for the transported pair. `zero_of_no_match` then gives
zero on both sides.
