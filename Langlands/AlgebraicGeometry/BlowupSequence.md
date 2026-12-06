# Finite blow-up sequences

`BlowupSequence X Y` encodes a finite succession of blow-ups of the kind
in Kollár's Definition 29. The empty sequence starts and ends at $X$. An
additional step consists of an ideal sheaf on the previous final scheme
and a blow-up along that ideal with the new final scheme as its source.
`BlowupSequence.hom` composes the maps back to $X$.
`BlowupSequence.HasSmoothCenters` says that each center, with its closed
subscheme structure, is smooth over the chosen base.
[Kollár, arXiv:math/0508332v3, Definition 29, p. 21](https://arxiv.org/abs/math/0508332v3)

`IsBlowupOf` uses an isomorphism over the target to the blow-up constructed
in `WeilConjectures.Blowup.Gluing`. The equivalence `isBlowupOf_iff` compares
this condition with the universal property of a blow-up. The blow-up makes
the pulled-back ideal invertible, and a map from any scheme with invertible
pulled-back ideal factors uniquely through it. In the converse direction,
the two universal properties give maps in both directions. Uniqueness
makes the composites identity maps.
[Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)

Each blow-up of a locally Noetherian scheme is proper by
`Scheme.IdealSheafData.isProper_blowupMap_of_isLocallyNoetherian`.
Its source is locally Noetherian by local finite type. Induction on the
sequence then proves properness of the composite.
