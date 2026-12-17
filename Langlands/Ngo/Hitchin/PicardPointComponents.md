# Picard components as connected components of a space of points

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.10, pp. 71–73,
uses the component group of the Picard stack and in §4.10.5 defines
anisotropy by its finiteness. This module compares two descriptions of
the underlying set of components. The comparison works for a commutative
group scheme $H$ over a scheme $X$ over a field $k$. The application
has $X$ a curve and $H=J_a$.

## Connected families

`picardIsoClasses X H` is the presheaf of isomorphism classes of the
bundle groupoid `bunStack X H.toGrp`. Over $\operatorname{Spec} k$,
`picardPointEquivalence` identifies this groupoid with the groupoid of
fppf $H$-torsors on $X$. It uses the canonical isomorphism of $X$ with
the fibre of the curve family over the identity parameter, reindexes
torsors along this isomorphism and transports the group along the
identity base change. The coherence isomorphisms for reindexing give
the inverse equivalence and the comparison `picardPointRestrict` with
`picardFiber` at a rational point of a parameter scheme.

`picardFamilyEquiv` identifies `picardComponents X H` with the quotient
of the presheaf's $k$-valued points by connected families. In one
direction, `picardPointClass` takes a torsor to its isomorphism class
under the inverse equivalence. In the other, one evaluates a representative
on $X$ and takes its torsor component. The restriction comparison shows
that the two maps respect the generating pairs coming from a connected
family. Isomorphisms preserve classes, so the unit and counit give the
two inverse identities. This part works over any field.

## Topology and extension of the field

Suppose $k$ is algebraically closed and `bunStack X H.toGrp` admits a
locally finite type smooth scheme atlas. Composing with
`isoClassesComponentsEquiv` gives `picardPointComponentsEquiv`, an
equivalence with the connected components of the space of points of
`picardIsoClasses X H` in `familyTopology`. In particular,
`anisotropic_iff_finite_pointComponents` transports the finiteness
criterion to that space.

For $b\colon\operatorname{Spec}\Omega\to\operatorname{Spec} k$ with
$\Omega$ algebraically closed, `picardGeometricFamilies` uses the
same space of points to compare with the quotient by connected
families at $b$. By `picardGeometricFamilies_class`, the image of a
torsor is the class of its presheaf restriction along $b$. Indeed,
restriction takes the unique point of $\operatorname{Spec}\Omega$
to the unique point of $\operatorname{Spec} k$, so the two classes
give the same topological component.

The atlas is a hypothesis. These are equivalences of sets for a fixed
presheaf. The module does not construct an atlas, compare group laws
or identify the quotient at $b$ with a separately defined Picard group
for the base-changed curve.
