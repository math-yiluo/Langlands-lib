# Coherence of the affine frame equivalence

`Langlands.GroupScheme.GLFrame.comparison` proves `ComparisonStatement`.
For every natural number $r$ the frame functors give equivalences from
finite projective modules of constant stalk rank $r$ with linear
isomorphisms to left fppf $\mathrm{GL}_r$-torsors with equivariant
isomorphisms. These equivalences respect scalar extension and the
standard section over arbitrary commutative rings.

The proof applies `comparison_of` to `realization`, `equivalence` and
`transport` in `Langlands.GroupScheme.GLFrame`. Fix $r$, choose a
realization $F$ of the frame functor, use its equivalence property at each
ring and choose a transport $\alpha$ for this same realization. The proof
of coherence uses only the specified effect of these data on points.

## The group isomorphisms

Test the isomorphisms on points over an arbitrary test scheme and compare
matrix entries. By `GeneralLinear.pointsEquiv_comp_baseChangeIso_hom`,
passing through the base change isomorphism preserves the matrix.
Each entry is the pullback of its coordinate section. For an identity
map, `baseChangeIdIso` induces the first projection. For two successive
maps, `Descent.pullbackComparison_hom_fst` identifies the first projection
after comparison with the composite of the two first projections. Thus the
entry sections have equal pullbacks along the two routes in each equation.
The identity and composition laws of `Spec` specialize these calculations
to the required ring maps.

## The torsor isomorphisms

To compare maps out of a torsor, it suffices to precompose with all affine
points over all structure maps, since these include its affine open cover.
For a point of a pullback, the first projection recovers a point of the
original torsor over the composite test. The second projection is prescribed
by the test. The pullback property therefore recovers the given point by
`rebasePoint`. This construction commutes with pulling back a torsor arrow
by `FppfTorsor.pullbackPointsEquiv_map`. The comparison of iterated with
direct pullback sends the twice lifted point to the directly lifted point
by `FppfTorsor.pullbackComparison_hom_fst`.

Consequently `Transport.rebase_point` and `Realization.map_point` convert
the two equations on scheme maps to equations of frames. At a test
$R\to U$ the identity equation cancels the intermediate factor $R$ in
$U\otimes_R(R\otimes_R P)$, by `ModuleCat.extendScalars_id_comp`.
For $R\to S\to T\to U$ the two ways of mapping

$$U\otimes_R P \longrightarrow U\otimes_T(T\otimes_S(S\otimes_R P))$$

agree by `ModuleCat.extendScalars_assoc`. Apply these identities to the
value of the initial frame at each vector in $U^r$, then use injectivity
of the point identification.

## The standard section

By naturality of the realization, it remains to restrict the standard frame
over the identity of $R$ along $f:R\to S$. Compare inverse frames on the
generators $1\otimes m$ of $S\otimes_R R^r$. The comparison for iterated
scalar extension takes such a generator to $1\otimes(1\otimes m)$.
The inverse standard frame over the identity sends the inner tensor to $m$.
The remaining coordinate map `TensorProduct.piScalarRight` is exactly the
inverse standard frame over $f$. This argument also works for rank zero
and for the zero ring.
