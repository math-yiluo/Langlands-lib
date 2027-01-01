# Roots and normalizers in the torus square

Consider a z-extension \(Z\to H_1\to H\) and a morphism \(r:T_1\to T\)
of maximal tori over the projection. This module gives the root and
normalizer compatibility needed for the inclusion of the dual groups
in Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §2.2,
p. 21. The arguments use the geometric cocharacters and the comparison
axiom of a matrix dual model.

The map \(X_*(T_1)\to X_*(T)\) is surjective by
`CentralTorus.torusLatticeMap_surjective`. Since the target lattice is
free, a linear right inverse exists. The correspondence for split tori
realizes it by a section of \(r\) over the algebraic closure. After this base
change, character pullback is injective and \(r\) is an epimorphism.

`projection_geometry` uses smoothness of the torus kernel and the fppf
quotient to give smoothness of the projection. The full kernel remains
central after base change. For the action of \(T_1\), smoothness implies
that every root of the target is a root of the source, and centrality of
the kernel gives the reverse inclusion. Thus character pullback is a
bijection on roots. The formula for coroots in an epimorphic torus square
with finite target Weyl image gives the dual bijection on coroots.
`dual_roots_bijOn` translates this back into the matrix root conditions.

For the normalizer statement the diagonal weights recover a lattice
automorphism from conjugation on the dual torus. `geometric_normalizer`
uses the split torus correspondence and the dual model's comparison
property to realize this action by a geometric normalizer element.
`descend_comparison` applies `descends_normalizer` to the base-changed
torus square. It projects this element to \(H\), composing with the
geometric section of \(r\) to construct an automorphism of \(T\).
Its inverse is constructed from the inverse normalizer element, and the
two actions commute with \(r\) by monicity of the torus inclusion. The
comparison property for \(H\) now gives the compatible matrix conjugation
in `dual_normalizers`.
