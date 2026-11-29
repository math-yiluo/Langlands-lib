# The geometric punctured line inside its compactification

Let \(k\) be a field with the chosen algebraic closure
\(\bar k\) = `AlgebraicClosure k`. For a scheme \(X\) over \(k\) the geometric
fibre \(\bar X\) is the base change `Scheme.Hom.geometricFiber` of \(X\) to
\(\bar k\) defined in the dependency `weil-conjectures`. The punctured line
\(\mathbf G_m\) is `fourierPuncturedLine k`, the open of the affine line
\(\mathbf A^1\) where the coordinate is invertible. No hypothesis is made on
\(k\) beyond being a field; in particular \(k\) need not be finite or perfect.

**The affine line.** The geometric fibre of the affine line is irreducible
(`irreducibleSpace_affineLine_geometricFiber`). It is smooth of relative
dimension one over \(\bar k\), hence regular, and it is connected because the
affine line is geometrically connected; a connected regular scheme is
irreducible. This follows the argument the dependency uses for smooth
geometrically connected curves.

**The punctured line.** The punctured line has a point
(`nonempty_fourierPuncturedLine`): the unit \(1\) on \(\operatorname{Spec} k\)
defines a \(k\)-point by `puncturedLineHomOfUnit`. Hence its geometric fibre
has a point (`nonempty_puncturedLine_geometricFiber`). The geometric fibre of
the punctured line is an open subscheme of the geometric fibre of the affine
line, by base change of the open immersion, and a nonempty open subset of an
irreducible space is irreducible. This gives
`irreducibleSpace_puncturedLine_geometricFiber`.

**Specialization to the boundary.** Let \(c\) be
`puncturedLineCompactification k`, the open immersion of \(\mathbf G_m\) into
a proper \(k\)-scheme \(Z\) through the affine line, and let \(\bar c\) be its
base change `Compactification.geometricFiber` to \(\bar k\), an open immersion
\(\bar\imath\colon \bar{\mathbf G}_m\to\bar Z\) with \(\bar Z\) proper over
\(\bar k\). The theorem `puncturedLine_geometricFiber_specializes` states: for
every point \(y\) of \(\bar{\mathbf G}_m\) there are a point \(y'\) of
\(\bar{\mathbf G}_m\) specializing to \(y\) and a point \(x\) of \(\bar Z\)
outside the image of \(\bar\imath\) such that \(\bar\imath(y')\) specializes
to \(x\).

The proof takes \(y'\) to be the generic point. The scheme
\(\bar{\mathbf G}_m\) is affine, nonempty and smooth of relative dimension
one over \(\bar k\), so its image in the proper scheme \(\bar Z\) is not
closed: a closed image would make it both proper and affine over
\(\bar k\), hence finite, which contradicts dimension one
(`not_isClosed_range_of_isProper` of the dependency). Since
\(\bar{\mathbf G}_m\) is irreducible, the closure of the image of its generic
point contains the closure of the whole image, and so meets the complement
(`exists_specializes_notMem_range` of the dependency).

This is the geometric hypothesis of
`AlgebraicGeometry.ProEtale.eq_zero_of_single_regular_hom_rightDerivedLowerShriek`
in the module `CondensedLisseVanishing`, for the punctured line over
\(\bar k\). It is used for the vanishing of the compact cohomology in degree
zero in Laumon 1987, Proposition (1.4.3.2)(i), p. 150. This module contains
only the statements above about the underlying spaces and proves nothing
about sheaves.
