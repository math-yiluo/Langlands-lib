# First adjunction in the rational Levi chart

In `RationalPointFamily.Connected.Finite`, `Reps hG` uses the full
subcategory `SmoothRep.finiteLengthProperty` on rational points with the
point topology and carrier universe `max (u+1) v`. For each subset $K$ of
the simple relative roots, take the corresponding standard Levi scheme
$M_K$. Representations of $M_K(k)$ and of the Levi subgroup of $G(k)$ are
related by pullback along `leviRationalPointHomeomorph`.

For a standard parabolic $P$ and its opposite $Q$, the four functors are
`induction` ($i_P$), `oppositeInduction` ($i_Q$), `jacquet` ($r_P$) and
`oppositeJacquet` ($r_Q$). All four are normalized. Induction pulls back by
the inverse Levi chart before inducing, while restriction pulls back along
the chart after taking the Jacquet module. The same
`standardCocharacterForDuality` selects $Q$ for both functors. The four
canonical finite-length preservation results for induction and Jacquet
restriction, together with preservation under pullback, justify these
restrictions on objects. The maps are the underlying smooth functor maps.

`frobenius` and `oppositeFrobenius` are the adjunctions $r_P\dashv i_P$
and $r_Q\dashv i_Q$. Each restricts `Twisted.coarseAdjunction` along the two
fully faithful inclusions using identity comparisons. Thus its unit and
counit are natural on all finite-length objects. The formulas after applying
the inclusions are those of `Adjunction.map_restrictFullyFaithful_unit_app`
and `Adjunction.map_restrictFullyFaithful_counit_app` with identity maps.
Unimodularity for the opposite radical comes from the dynamic unipotent
theorem applied to the inverse cocharacter.

This internal construction uses the first-adjointness convention of
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, arXiv:2607.10660v1, §2.6 and proof of Proposition 3.8.3, pp. 42–43,
specialized to connected groups. It is defined before fixing a support size.
