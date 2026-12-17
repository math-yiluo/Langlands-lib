# Constancy of the marked component, stabilizer and inertia

`Langlands.AlgebraicGeometry.normalizationMonodromy` proves
`NormalizationMonodromyStatement`. The proof uses smoothness and properness of
\(p = \xi \mathbin{\gg} y\) from `IsSimultaneousNormalization`. The curve and
birational hypotheses play no further role. The component and group arguments
apply to any smooth proper family with the given section and action.

## The marked component

Write \(C\) for `SectionComponent.componentSet p b hb`, the union in \(Z\) of
the connected components through the section in the residue fibres.
`SectionComponent.isClosed_componentSet_of_isProper` proves that \(C\) is
closed using only properness and the section. Factor \(p\) as
\(Z \xrightarrow{r} T \xrightarrow{q} S\) with
`r = p.toNormalization` and `q = p.fromNormalization`. The induced section
\(a = r \circ b\) of the integral morphism \(q\) is a closed immersion.
The key equality is
\[
C = r^{-1}(a(S)).
\]

* Each residue fibre of \(q\) is affine of Krull dimension at most zero by
  integrality. In this spectral space all specializations are trivial. Each
  quasi-compact open is constructibly closed and stable under specialization,
  hence closed. This gives total disconnectedness. By functoriality of the
  selected components, \(r\) therefore sends each selected component into the
  singleton selected by \(a\) in the corresponding fibre.
* Conversely, `Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper`
  gives connectedness of \(r^{-1}(a(s))\). This set lies in the fibre over
  \(s\) and contains \(b(s)\). The residue fibre embeds in \(Z\) with image
  \(p^{-1}(s)\), so the set lies in the selected component.

For openness, `SectionComponent.flatFinitePresentationOpenness` applies since
smoothness implies flatness and local finite presentation, `smoothGeometricallyReduced`
gives geometrically reduced fibres, and properness gives quasi-compactness
and quasi-separatedness. To identify the trace of \(C\) under a field-valued
point, `SectionComponent.preimage_componentSet_field` uses
`preimage_componentSet_of_isPullback_locallyOfFiniteType`. Over a one-point
base the selected union is exactly the connected component of the section
point, here `geometricFiberMark`.

## Stabilizer and fixed points

The first projection intertwines the fibre action and the original action,
and it sends the mark to the value of \(b\). Thus \(g\) stabilizes the
marked component precisely when the translated section \(g \circ b\) lands
in \(C\) at the underlying base point. The inverse image of \(C\) by this
section is clopen in the connected base. Membership at one point is
equivalent to the whole translated section having image in \(C\).

A geometric fixed point on the marked fibre component projects to a
geometric fixed point in \(C\). Conversely, suppose such a point in \(C\)
exists. Only now do we use the order hypothesis. It supplies a positive
integer invertible on the base that kills \(g\), hence kills its image
under the action. By `tameFixedLocus` the relative equalizer
\(j : E \to Z\) of this automorphism and the identity has smooth proper
structure map \(E \to S\).

The fixed point factors through the equalizer in the category over \(S\),
so \(j^{-1}(C)\) is nonempty. This clopen subset has open and closed image
in \(S\) by smoothness and properness, and therefore meets every fibre.
For a field-valued point \(s\), lift a point of this subset over the
underlying base point to \(E_s\) by surjectivity of the map from the
scheme pullback to the set-theoretic fibre product. Take a geometric point
there using an algebraic closure of its residue field. Its image in
\(Z_s\) lies in the marked component. The equalizer identity and the two
pullback projections prove fixedness as an equality of morphisms.

Both conditions defining the generating set of `componentInertia` are thus
independent of the field-valued point. Taking `Subgroup.closure` gives
equality of the inertia groups, and the translated section test gives
equality of the stabilizers. The proof chooses the common pair at a geometric
point over any one point of the nonempty base, in the order inertia then
stabilizer.
