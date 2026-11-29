# The right adjoint of a smooth block inclusion

Suppose a family of full subcategories decomposes the category of smooth
complex representations in the sense of Renard A.IX. Every object is a
coproduct of its components, and morphisms between distinct factors vanish.
`decompositionProjectionFunctor` takes the component at a fixed index.
Its definition uses the coproduct cofan supplied by the decomposition.

`decompositionInclusionProjectionAdjunction` is the adjunction from that
factor's inclusion to the projection. For a morphism from a factor object
to an ambient object, the forward Hom map is composition with the
projection to the chosen component. Its inverse composes with the
summand inclusion. The projection and inclusion split, and the vanishing
of off-diagonal morphisms makes every incoming morphism from the chosen
factor land in that component. Naturality in the source is associativity
of composition, so the right adjoint and its maps are recovered from
these Hom equivalences.

This construction supplies the projection used after opposite Jacquet
restriction in (VI.10.4.3) when the Levi category has the decomposition
at hand. It does not prove the representation-theoretic decomposition.

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, A.IX, printed p. 268 / PDF p. 274,
and VI.10.4, printed p. 210 / PDF p. 216.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
