# Carrying a vertex in two charts

`Langlands.Endoscopy.Weighted.Facet.normalizerCarryingStatement` proves
`NormalizerCarryingStatement` from `FacetCellCoveringReduction`. The argument
derives the compatibility of representatives from the two special positions,
the common Levi root set, and the restriction of charts. It uses the apartment
description of normalizer actions in `FacetSplitApartmentProof` and the
denominator theorem in `FacetSpecialTameProof`.

Write \(J\) for the map on rational points induced by the chart inclusion
\(j\), \(v_0\) for the special position and \(v\) for the vertex. The proof
constructs a point \(g\) in the smaller group and a position \(w\) such that
both \(n\) and \(g\) carry \(v\) to \(w\) in the smaller chart, while \(Jg\)
carries \(v\) to \(w\) in the enclosing chart. The first two motions give
\(n^{-1}g\in U.\mathrm{compact}.K\) by `motion_coset_iff`.

## Lifting the enclosing representative

Let \(A_0\) be the maximal split torus supplied by specialness of the enclosing
chart. The key inclusion in `centralizer_le_range` is that its centralizer
lies in the image of \(j\), on every test scheme.

Choose a parabolic for the enclosing Levi. By `Restricts.exists_direction`
its Levi is the centralizer of an apartment cocharacter. The cocharacter
commutes with \(A_0\) and therefore factors through \(A_0\) by maximality.
Consequently the centralizer of \(A_0\) lies in this Levi. To compare the two
Levi embeddings, the vanishing criterion `Restricts.pairing_eq_zero_iff`
and `Restricts.le_centralizer` put the smaller Levi inside the enclosing
one. The two geometric Lie algebras have expansions with the same toral
summand and the same root coordinates. Scalar extension thus gives equality
of Lie dimensions over the ground field. By
`Lie.dimension_lt_of_proper_closedSubgroup`, the closed embedding of these
smooth Levi groups into the connected enclosing Levi is an isomorphism.
This places the enclosing Levi in the image of \(j\).

In `identify`, lift \(A_0\) to the smaller group. Both the lift and the
given split torus \(A\) factor through the same geometric chart torus after
scalar extension. Faithfulness of pullback gives commutation over the
ground field. Maximality of \(A\) gives a factorization of the lift through
\(A\), and maximality of \(A_0\) makes the factor an isomorphism. In
particular \(Jn\) normalizes the rational points of \(A_0\).

Enclosing specialness supplies a fixer \(g_0\) of \(v_0\) acting like \(Jn\)
on these torus points. As the local field is infinite,
`normalizerPointsInfiniteField` puts \((Jn)^{-1}g_0\) in the scheme-theoretic
centralizer on rational points. Lift this difference to \(z\) and put
\(g=nz\). Then \(Jg=g_0\). Every smaller apartment cocharacter maps to one
factoring through \(A_0\), so conjugation by \(Jg\) on these cocharacters
agrees with conjugation by \(Jn\). This is the conclusion of `representative`.

## A common displacement

`averaged_difference` averages \(v-v_0\) over the finite weight image of
the enclosing transport. The position equations imply that the shifts
cancel in this difference. Thus the average \(\ell\) agrees with \(v-v_0\)
on every enclosing root. It is invariant on the entire character lattice
under both transports, which have the same weight action.

In `conjugate_directions`, clear the denominators of \(\ell\) and use
`Realizes.exists_inApartment` and `InApartment.exists_cocharacter` to
realize the integral functional on \(A\). Write \(\ell=\delta\xi\), with
\(\delta\) the reciprocal of the clearing integer. Conjugation by \(n\)
induces an automorphism \(\sigma\) of \(A\). Apply `exists_leviWeyl_restrict`
to the inverse action to obtain a subsystem Weyl element \(b\) such that
the restriction of \(b\chi\) is the restriction of \(\chi\) composed with
\(\sigma\). Hence the conjugate cocharacter has pairing
\(\xi'(\chi)=\xi(b\chi)\).

Put \(c=\ell\circ b-\ell\) and \(w=v+c\). The two rational cocharacters
have invariant pairings by `InApartment.weight_transport`, so \(c\) is
invariant and `SubsystemMotion.position_add` gives both position equations
at \(w\). On every enclosing root \(\alpha\) we have

\[
 v(\alpha)=v_0(\alpha)+\delta\xi(\alpha),\qquad
 w(\alpha)=v_0(\alpha)+\delta\xi'(\alpha).
\]

## Transporting depths and heights

`bounds_of_conjugate` evaluates the two cocharacters at a uniformizer.
Its distinct integral powers distinguish the integral weights.
`adjoint_point_expand` gives the diagonal action, with weight zero on
the toral summand and weight \(\xi(\alpha)\) on the root line \(\alpha\).
Thus a weight \(m\) eigenvector has root coordinates only at weight \(m\)
and can have a toral part only if \(m=0\). For such a vector the depth
\(d\) bound at \(v\) is exactly the depth \(d-\delta m\) bound at \(v_0\).
Indeed, the root threshold is \(d-v(\alpha)=d-\delta m-v_0(\alpha)\).
The same formula holds at \(w\) with \(\xi'\).

Conjugation intertwines the two diagonal actions. A fixer of \(v_0\)
preserves each shifted base bound, so it carries each summand of a vector
to the required bound at \(w\). `bound_map` adds the toral part and the
individual root lines. Applying the argument also to the inverse gives
equivalence of bounds.

Apply this to \(n\) in the smaller chart and \(Jg\) in the enclosing chart.
`Restricts.fixes_of_map` and `SubsystemMotion.bounds_of_map` give the base
fixing and the bounds for \(g\) in the smaller chart. In particular \(g\)
belongs to its special compact. The height identities follow because base
fixers have zero height and `reflection_character` implies that \(b\) fixes
the restrictions of rational characters. `SubsystemMotion.height_map`
transfers the identity for \(g\) to \(Jg\).

Finally, suppose \(v\) is admissible at depth \(d\). By `specialTameStatement`,
the values of \(v_0\) on the smaller roots have denominators prime to the
residue characteristic. The same follows for \(\ell\) on those roots by
subtraction. For a reflection the difference \(\ell(b\chi)-\ell(\chi)\)
is an integral multiple of such a root value. `tame_difference` extends
this to the generated group by adding differences for products and
negating a difference for inverses. Thus \(c\) has prime-to-characteristic
denominators on all characters, even though the averaging argument only
controls the denominators of \(\ell\) on roots. Adding \(c\) preserves the
required denominators of \(v\) and leaves the depth \(d\) unchanged.
