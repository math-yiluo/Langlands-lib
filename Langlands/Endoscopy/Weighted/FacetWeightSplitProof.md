# Relative splitting of the Arthur hull weight at a special base point

`Langlands.Endoscopy.Weighted.Facet.faceSplittingStatement` proves
`FaceSplittingStatement` from `FacetWeightSplit`. The two inherited data
have common root and apartment data, with the characteristic and rank
bounds, invariant metric and base position of that statement. For
parabolics with the same Levi roots \(T\) and parabolic roots \(q\), one
list \(a_j\) enumerates the nonempty positive-root faces of \(T\) on the
central flat of the fixed Levi with roots \(S\). Each field has its own
parabolics \(L_j\) realizing this list. Writing \(v_J\) for `J.faceWeight`,
\(H_L\) for `L.heightVector` and \(u_a\) for `a.kernel t e`, the identity
in each field is

\[
 v_J(gx)=v_J(g)+
   \sum_j v_{L_j}(g)\,u_{a_j}\bigl(H_{L_j}(gx)-H_{L_j}(g)\bigr).
\]

The weights are viewed in \(\mathbb C\). The kernels depend on the common
Euclidean data and the face list.

## Realizing a face with the required compact subgroup

`Inherited.RootParabolic.nonempty_parabolic` starts with a rational
parabolic and Levi with the prescribed root supports. It follows the
chart construction of `RootParabolic.exists_parabolic` in
`FacetParabolicModel`. The theorem `subsystemChart` supplies a chart
for the Levi and an isomorphism to the given Levi. Composing with this
isomorphism leaves its image in the ambient group unchanged. The
inclusion of the fixed Levi therefore factors through the new chart.
The restriction of charts along this factorization, together with
`subsystemTransportStatement` and metric invariance, gives bijectivity
of the height coordinates by `bijective_eval_of_retains`.

Write \(i_L:L\to G\) for the resulting closed inclusion. The compact
subgroup required in `Inherited.Parabolic` is the inverse image of the
ambient integral points under \(i_L(F)\). Apply
`integralModelSchematicClosure` to \(i_L\) in the given base model
\(\mathcal G\) over the valuation ring. For the resulting model
\(\mathcal L\), `Hom.IsSchematicClosure.integralPoints_eq_comap` gives

\[
 \mathcal L(\mathcal O_F)=i_L(F)^{-1}\bigl(\mathcal G(\mathcal O_F)\bigr).
\]

This supplies both the model and the compact equality directly. The
construction needs no special position theorem for \(L\). The original
parabolic supplies the Lie support and its Levi supplies a unipotent
radical. `Y.parabolics.enlarge` gives the local parabolic data using
containment of the fixed Levi.

For a direction \(h\) on the central flat of \(S\),
`J.faceRootParabolic` gives the Levi roots in \(T\) vanishing at \(h\)
and parabolic roots consisting of \(q\setminus T\) together with the
roots in \(T\) nonnegative at \(h\). Applying the construction above
proves `faceParabolicStatement`.

## Splitting in both fields

The proof applies `faceSplitting_of_faceParabolic` from
`FacetChamberStatement`. `splittingAtZero` gives the Euclidean splitting
identity, and `rootSet_of_splitApartment splitApartmentStatement` gives
the root set property in the fixed apartment. The new face parabolic
theorem applies separately at each field universe. The reduction uses
these parabolics to obtain the chamber dictionary and positivity of the
negative heights in each field. It then uses `faceSplitting_of_pieces`
with the same `innerFaces` enumeration on both sides. The original
weight gives the separate term \(v_J(g)\), leaving precisely the sum
over nonempty positive-root faces.
