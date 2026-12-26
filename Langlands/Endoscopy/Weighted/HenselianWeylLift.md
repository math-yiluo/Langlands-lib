# Lifting Weyl elements of a maximal torus over a strictly Henselian ring

The main result, `exists_affinePoint_conj_eq_of_normalizes`, says that the Weyl group of a
fibrewise maximal torus over a strictly Henselian ring is realized by integral points: the
surjectivity \(N(R)\to W\) of Conrad, *Reductive group schemes* (2014), Example 6.4.3, as
formalized in `affineSplitNormalizerWeyl`, applied to the action of a geometric normalizing point.

## Base change of the relation `Induces`

`induces_baseChange`: if \(n\in G(S)\) induces \(w\in\operatorname{Aut}(P)\) on the split torus
\(i:\mathbb G_m^I\to G\) (`AffineSplitNormalizerWeyl.Induces`), then for every
\(b:S'\to S\) its base change `baseChangeBasePoint b G n` induces \(w\) on the base-changed
split torus `(splitTorus.baseChangeIso b I).inv ≫ (baseChange b).map i`. The normalizing
property is transported by `IsNormalizingPoint.baseChangeBasePoint` and
`IsNormalizingPoint.transport`; the character identity follows from the coordinate comparisons
`splitTorus.pointsEquiv_coordinateBaseChangeHom` and `splitTorus.pointsEquiv_baseChangeIso_inv`.

## Points over an algebra as base points

For an \(R\)-algebra \(A\), `algSpecOverIso` identifies the affine test object of \(A\) with
\(\operatorname{Spec}A\) over \(\operatorname{Spec}R\), and `affinePointsBaseChangeEquiv` is the
resulting multiplicative bijection between \(G(A)\) and the base points of the base change
\(G_A\) over \(\operatorname{Spec}A\) (through `baseChangeBasePointsEquiv`). It is natural for
homomorphisms (`affinePointsBaseChangeEquiv_comp`), sends the point given by a section \(n\)
of \(G\) to `baseChangeBasePoint` of \(n\) (`affinePointsBaseChangeEquiv_constantPoint`), and so
identifies the images of a homomorphism on both sides
(`exists_affinePointsBaseChangeEquiv_comp_iff`). `exists_comp_iso_inv_comp_iff` records that
precomposing a homomorphism with an isomorphism does not change its image on points.

## The lifting theorem

`exists_affinePoint_conj_eq_of_normalizes`: let \(R\) be a Henselian local ring with separably
closed residue field, \(G\) reductive over \(R\), \(i_1:T_1\to G\) a closed relative torus maximal
on every fibre, and \(A\) an infinite field over \(R\). If \(c\in G(A)\) normalizes
\(i_1(T_1(A))\), there is \(n\in G(R)\) whose image in \(G(A)\) acts on \(i_1(T_1(A))\) by
conjugation exactly as \(c\) does.

*Proof.*

1. \(T_1\) splits (`RelativeTorus.IsTorus.isSplitTorus_of_henselian`); choose
   \(e:T_1\simeq\mathbb G_m^I\) and put \(i=i_1\circ e^{-1}\), still closed and fibrewise maximal.
   Over the local ring \(R\), `localSplitDataOfFibrewiseMaximalTorus` gives a root datum \(P\)
   realized on every field fibre and free root lines.
2. Base change to \(\operatorname{Spec}A\): the split torus \(i'\) of \(G_A\) is closed, fibrewise
   maximal (`IsFibrewiseMaximalTorus.baseChange_coordinates`) and carries the same root datum
   (`IsFibrewiseRootDatumOf.baseChange`). Under `affinePointsBaseChangeEquiv`, the base points
   of \(i'\) are the images of \(i_1(T_1(A))\).
3. \(G_A\) is connected reductive over the infinite field \(A\)
   (`IsReductive.isConnectedReductive_baseChange`), so by `normalizerPointsInfiniteField` the
   normalizer and centralizer points of \(i'\) are the abstract normalizer and centralizer of
   its base points. Hence the image \(c'\) of \(c\) is a normalizer point, and clause 2
   (`AffineSplitNormalizerWeyl.exists_weylGroup_of_mem_normalizerPoints`) gives \(w\) in the
   Weyl group induced by \(c'\).
4. Clause 1 of `affineSplitNormalizerWeyl` over \(R\) (whose spectrum is connected,
   `HomScheme.TorusChart.connectedSpace_spec_of_isLocalRing`) gives a section \(n\) of \(G\)
   inducing \(w\); by `induces_baseChange` its base change \(n'\) induces \(w\) on \(i'\).
5. By `Induces.inv` and `Induces.mul`, \(n'^{-1}c'\) induces \(ww^{-1}=1\), so it centralizes
   \(i'\) (`Induces.mem_centralizerPoints`), i.e. commutes with all base points of \(i'\). Hence
   \(n'\) and \(c'\) act alike on them, and pulling back along `affinePointsBaseChangeEquiv`
   (with `affineMap_constantPoint`) gives the claim for the \(R\)-point given by \(n\).

## Forgetting a base change

`forgetBaseChangeMulEquiv_symm_normalizes` and `forgetBaseChangeMulEquiv_conj_eq` transport the
hypothesis and the conclusion of the lifting theorem through `forgetBaseChangeMulEquiv`, for a
scalar tower \(C\to D\to A\): a point normalizing a subgroup on \(A\)-points still normalizes the
base-changed subgroup, and a point of the base change over \(D\) acting like \(c\) gives, after
forgetting the base change, a point acting like the image of \(c\).
