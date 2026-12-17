# Affine dimension on geometric fibres

`Langlands.AbelianScheme.affineDimensionAt` proves
[`AffineDimensionAtStatement`](AffineDimensionAt.md). Let \(P\) be a smooth
commutative group scheme of relative dimension \(d\) over a scheme \(S\).
At each \(s\in S\), the affine dimension \(\delta_s\) of the neutral geometric
fibre is well defined, satisfies \(\delta_s\le d\), and is preserved by
arbitrary base change.

## Independence of the relative identity component

Suppose \(q:H\to A\) is a geometric Chevalley quotient over an algebraically
closed field and \(e:G\simeq H\) is a group isomorphism. The composite
\(q\circ e\) is smooth and surjective. Applying `GroupScheme.kernelSquareIso`
to the square with sides \(e\) and \(\mathrm{id}_A\) identifies its
scheme-theoretic kernel with that of \(q\). This isomorphism preserves
smooth relative dimension, affineness and connectedness. Thus
`HasAffineDimension.of_iso` transports the witness for \(H\) to one for \(G\).

Two open subgroups representing the relative identity component of \(P\)
represent the same subgroup functor, so `IsRelativeIdentityComponent.iso`
gives an isomorphism over \(P\). Pulling it back to the chosen geometric
point over \(s\) and applying the preceding argument shows that any such
subgroup computes the same predicate. This is
`hasAffineDimensionAt_iff_of_component`.

## Existence, uniqueness and the bound

`RelativeIdentityComponent.smoothExistence` supplies an open subgroup
\(J\hookrightarrow P\) with geometrically connected fibres. The inclusion
is a monomorphism, so \(J\) inherits commutativity. The open immersion has
relative dimension zero, so \(J\to S\) is smooth of relative
dimension \(d\). Its fibre \(G\) over \(\overline{\kappa(s)}\) retains
this dimension and is connected. The lemma `quasiCompact_of_smooth_connected`
applied over this field gives the quasi-compactness needed for the dimension
formula.

By `chevalleyDimensionFormula`, there is a geometric Chevalley quotient
\(G\to A\). Applying the formula to this quotient gives a kernel of dimension
\(\delta\) and an abelian variety of dimension \(a\) with
\(d=\delta+a\). Hence \(\delta\le d\). By the component comparison, every
witness at \(s\) gives an affine dimension of this same \(G\), and
`chevalleyQuotientUniqueness` identifies it with \(\delta\).

## Change of base

Let \(b:T\to S\) and \(t\in T\). By `RelativeIdentityComponent.smoothBaseChange`,
the pullback of a relative identity component of \(P\) is a relative identity
component of \(P_T\). The residue field map extends to a map
\(\overline{\kappa(b(t))}\to\overline{\kappa(t)}\). Along the corresponding
map of spectra `RelativeLevi.geometricPointMap b t`,
`chevalleyQuotientBaseChange` preserves the affine dimension.
`RelativeLevi.geometricFiberBaseChangeIso` identifies this extension of the
original geometric fibre with the geometric fibre of the pulled-back
component at \(t\). This proves `HasAffineDimensionAt.baseChange`.

Conversely, choose the affine dimension at \(b(t)\) by existence. It pulls
back to an affine dimension at \(t\). Since \(P_T\to T\) is again smooth of
relative dimension \(d\), uniqueness at \(t\) identifies any given affine
dimension there with the one chosen at \(b(t)\).
