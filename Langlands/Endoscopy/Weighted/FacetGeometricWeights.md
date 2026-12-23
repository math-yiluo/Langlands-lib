# Geometric root support from an apartment cocharacter

The parabolics used in the face decomposition of Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §§4.7(5) and 5.3, require matching algebraic subgroups and
root labels. This module derives the geometric Lie tests for the parabolic
and centralizer attached to a rational cocharacter from `Chart.InApartment`.
The calculation uses `dynamicLie`, the dynamic subgroup Lie description
of Conrad–Gabber–Prasad, Proposition 2.1.8(1).

For a chart `C` and an integral functional `w` on the character lattice,
`C.weightProjection w s` keeps the toral part and the root coordinates
whose weights \(w(\alpha)\) belong to \(s\subseteq\mathbb Z\).
`InApartment.weight_support` computes the support of a rational
weight vector after extending scalars to the separable closure. In the
chosen chart, the cocharacter acts on each root coordinate by the
corresponding power and fixes the toral part. Distinct integer powers
are distinguishable on the units of this infinite field. Consequently,
when \(0\in s\), the projection acts as the identity on the extension of
a rational weight space with weight in \(s\) and as zero otherwise.

`InApartment.mem_range_iff_fixed` treats a homomorphism whose rational
differential has image the sum of weight spaces indexed by a sequence
with range \(s\) containing zero. The geometric differential image is
spanned by extensions of the rational image, so the projection fixes it.
Conversely, the whole geometric Lie algebra is spanned by extensions of
rational vectors. The rational weight decomposition shows that the
projection maps each such extension into the geometric image. This proves
the converse and gives `InApartment.mem_range_iff` in coordinates.

Use the closed representatives of the two dynamic subgroup functors to
convert dual number membership into a differential image test.
For the centralizer the sequence is constantly zero. For the parabolic
it enumerates the nonnegative integers. Thus `InApartment.mem_centralizer_iff`
requires vanishing outside weight zero, and `InApartment.mem_parabolic_iff`
requires vanishing at negative weights. The toral part is arbitrary in
both cases.
