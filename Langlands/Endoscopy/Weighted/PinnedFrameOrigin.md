# Recovering the reference lift from the toral class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, uses the sum of a central term and a covering Lie element in the definition of \(\varphi(y,X)\). The common representatives in (3)–(4), pp. 153–154, require consistent choices of lift. Here the stable class is first tested in the smaller Levi, where the original vector lives.

## Uniqueness of the two summands

For a `FrameLeviCover` over a characteristic zero field with affine ambient and Levi groups, `FrameLeviCover.Shift.split_unique` identifies any two presentations of one rational vector as a differential image plus a vector central in the ambient group. A full scheme centralizer gives Lie centrality by the adjoint differential. After inclusion in the ambient Lie algebra, the difference of central terms lies also in the image of the differential of the simply connected derived cover. These subspaces are complementary. Injectivity of the Levi inclusion on tangent spaces identifies the central terms. Injectivity of the differential of the covering projection identifies the lifts. Thus `Shift` at a fixed vector is a subsingleton.

## The finite comparison

Use the [finite torus match](DiagramFiniteShift.md) over a finite dimensional complete ultrametric normed extension of a nonarchimedean local field of characteristic zero, with the geometric coordinates in an algebraic closure. Given a `FiniteShift`, `toral_bij` identifies the stable toral classes upstairs and downstairs by the shifted differential, using the inner-class identification and the Levi shift theorem. `central_iff` characterizes the transported rational central vector by its geometric central coordinate, using uniqueness of transport.

Fix [integral bases](PinnedFrameBases.md) for the covers of a descent, Lie diagram and inner data for the covering pinning, a `CenterExtension` along the projected torus map, and the resulting based shift. Use the separable closure as geometric field. For a finite shift in this diagram, `Matches` tests membership of the actual lower vector in the shifted stable toral class and centrality of the transported term in the reference ambient connected centralizer. By `matches_iff` this is equivalent to membership of the actual covering lift in the prescribed stable toral class and equality of the two central terms. Surjectivity in `toral_bij` supplies a lift, and `split_unique` identifies it. The converse uses the forward map and the original decomposition.

Under these tests, `pinnedShift` uses the identity identifications of the two groups. `integral` uses the factorization of the lower pinned torus through the frame torus. The [adjoint construction](PinnedFrameAdjoint.md) applies assuming `PinnedLeviExtensionStatement` and levels at every survivor.

`ToralMatch` tests the lower class and ambient centrality for every rational central vector at the specified coordinate. With a finite shift this is equivalent to `Matches` by `central_iff`. Given quasi-splitness of the group labelled `b₀`, a rational source vector in the source stable toral class, `ToralMatch`, `PinnedLeviExtensionStatement` and simultaneous levels, `exists_pinnedShift` constructs a finite shift with these tests and an adjoint family. The comparison of toral coordinates with the actual lower vector remains an input.
