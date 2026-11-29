# The inclusion of a fixed-field étale site

`FixedFieldEtaleSite X` uses the actual étale arrows to `X` in the
fixed-field fibre, tested after the equivalence to saturated presentations.
`fixedFieldEtaleInclusion` includes these arrows into `VaryingFieldEtaleSite`
over the same space. The triangle maps in the image have identity field
component. Conversely any varying-field triangle between those arrows
has identity field component by the triangle equation. Its analytic
component, composed with the scalar-extension unit, recovers a unique
fixed-field map. This proves full faithfulness.

The inclusion preserves and reflects joint surjectivity of covering
families. Its functor on points agrees with the fixed-field functor
because projection after scalar extension along the identity is the
scalar-extension unit on points.

`FixedFieldEtaleComparisonStatement` states the further comparison of
the two sites via this inclusion in the two independent analytic
universes. The inclusion is an equivalence continuous in both directions
in the sense that it is continuous and cocontinuous for the generated
topologies. Every varying-field test arrow lies over an isometric
isomorphism. To prove essential surjectivity one descends its source
along that isomorphism using the Cartesian scalar-extension map. The
étale condition for the descended arrow uses preservation of étale
maps by scalar extension along an isometric field isomorphism. The
site comparison is a proposition definition.

This is a derived comparison using the fibre category and the description
of a varying-field morphism in Berkovich, *Étale cohomology for
non-Archimedean analytic spaces*, §1.4, printed p. 30 (PDF p. 27), and the
small étale site with jointly surjective coverings in §4.1, printed p. 82
(PDF p. 79). See also Berkovich, *Étale equivariant sheaves on p-adic
analytic spaces*, §1.1, printed and PDF pp. 1–2, for the fibre over a
fixed field and the use of semilinear automorphisms.
