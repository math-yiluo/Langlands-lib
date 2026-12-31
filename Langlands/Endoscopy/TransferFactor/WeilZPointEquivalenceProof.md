# Relative factors at corresponding points of simultaneous z-extensions

`Weil.zPointEquivalence` proves
[`Weil.ZPointEquivalenceStatement`](WeilZPointEquivalence.md) over a
nonarchimedean local field $F$ of characteristic zero. Write $z,w$ for
the two [presentations](WeilZExtension.md), with endoscopic isomorphisms
$\alpha:H\to J$ and $\beta:H_1\to J_1$ over $F$. For $h,h'\in H_1(F)$
and $g,g'\in G'(F)$, the comparison of witnessed values is
$$
  \Delta_z(h,g;h',g') = \Delta_w(\beta(h),g;\beta(h'),g').
$$
The reference pair $(h',g')$ must match. The theorem compares given
values for compatible presentations and makes no assertion of existence.

The lift rule and the observation on equivalence are in Langlands and
Shelstad, *On the definition of transfer factors* (1987), §4.4, pp. 33–34.
We apply the rule to the relative factor of §3.7, p. 28. The ordinary
matrix equivalences downstairs and upstairs use multipliers in the
respective ambient dual centers, a special case of §1.2(iii), pp. 5–6.
The lifted matrix $y$ conjugates both Weil sections. The page numbers
refer to `langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Transport of the image relation

In `image_iff`, start with an image witness for $\alpha(a)$ as in §1.3,
pp. 6–7. Compose its endoscopic torus inclusion with $\alpha^{-1}$.
[`PointTransport.admissible`](WeilPointCoordinates.md) gives admissibility
for the resulting inclusion, and `pull_point` gives the point $a$.
Conversely, compose an inclusion for $a$ with $\alpha$. Pulling this
inclusion back gives the original one, so the reverse implication of
`admissible` applies. Both directions keep the torus point, the map
between the two tori and the conjugator on the quasi-split side.

At each level, `identify_map` first identifies the quasi-split pinnings.
The heterogeneous equality of cocharacter maps then becomes an equality
between maps into the same lattice. There are two applications of
`image_iff`.

* Downstairs, $p_J(\beta(h))=\alpha(p_H(h))$. Thus the same strongly
  regular element of $G(F)$ witnesses projected strong regularity on
  either side.
* Upstairs, apply the equivalence with $\beta$ to each $t\in G'_1(F)$.
  Both presentations use the same lifted twist and projection to $G'$.
  Hence $t$ is a matching lift of $(h,g)$ precisely when it is a matching
  lift of $(\beta(h),g)$.

## Evaluation on common lifts

Suppose $(h,g)$ matches. Choose a matching lift $t$ and take a reference
lift $t'$ from the witness for $z$. The lift equivalence gives both
matches for $w$. By [`ZTransferData.at_lifts`](WeilZRelativeProof.md),
both evaluations can use $t,t'$, each with the cochain chosen for its own
lifted twist. The strong regularity of $g,g'$ gives that of $t,t'$ by
[`regular_lift`](WeilZRegular.md).

Identify the lifted twists, pinnings, pairing family and reciprocity maps,
and rewrite the sections for $w$ as the conjugates by $y$. The inner-form
part of [`pointEquivalence`](WeilPointEquivalenceProof.md) now gives the
equality using the upstairs matrix equivalence and torus compatibility
for $\beta$. It allows the two cochains to differ. The downstairs image
comparison uses the torus compatibility for $\alpha$ directly, so it
requires no separate calculation with the downstairs multiplier or the
lift of the conjugating matrix.

If $(h,g)$ has no matching lift, any matching lift for $(\beta(h),g)$
would give one for $(h,g)$. Thus `zero_of_no_match` forces both witnessed
values to be zero.
