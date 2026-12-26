# Characters attached to ordinary elliptic rotation classes

For a strongly regular reference rotation with plane signs $z$, let $b$ be the [cocycle of any special conjugator](ProductRealRotationInvariant.md) to a real point. Write $r$ for the target plane signs in the order of the reference angles. `IsRotationInvariant.class_eq` computes the ordinary class as the image of $r/z$ under [the sign equivalence](RealEllipticOrdinary.md). The criterion `class_eq_iff` says that equality of these classes is equivalent to real special orthogonal conjugacy of the targets.

## Removing scalar signs

`RotationDual` is the quotient of the group of dual signs by its subgroup of constant tuples. For $r$ and $z$ with the same number of positive planes, `signLabel_diagonal` matches positive indices by a bijection and extends it to a permutation. Reindexing the product defining `signLabel` shows equality on scalar signs. Thus the quotient carries a character `rotationLabel` with values

$$
\mathrm{rotationLabel}(r)([t])=\mathrm{signLabel}(r/z)(t)
=\prod_{i:r_i\ne z_i} t_i.
$$

This map of sign assignments into characters is injective. Pulling back along the quotient recovers the character of $r/z$, which determines the sign ratio by injectivity of `signLabel`.

## Pairing a conjugator cocycle

`IsRotationInvariant.character` descends the ordinary pairing of the class of $b$ directly to `RotationDual`. Its definition requires no choice of target mark. The proof of descent uses the existence of a mark and the same scalar cancellation. `character_eq` identifies it with `rotationLabel` for every such mark. In particular `character_eq_iff` shows that the characters detect real classes inside the geometric orbit. The allowed labels retain the full signature condition. Triviality on scalar signs alone is not used to characterize this image.

Finally `IsRotationInvariant.opposite_eq` identifies the ordinary value with the restriction of the normalized opposite-component pairing to the identity point and zero weight. The comparison uses the sign part of the pairing and asserts no twisted conjugacy relation between the rotations.
