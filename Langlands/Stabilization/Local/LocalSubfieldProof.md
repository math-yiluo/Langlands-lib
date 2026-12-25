# Descending the intermediate extension

`Langlands.Stabilization.Local.LocalSubfield.descend` proves
`Langlands.Stabilization.Local.LocalSubfield.Statement`, the choice of
an intermediate field in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.9, printed p. 1250 (PDF p. 689),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
Write \(w\) for the unique place of \(E\) over \(v\) and \(S\) for the
prescribed Galois intermediate field of \(E_w/F_v\).

## Finite places

The hypothesis that `FinitePlacesAbove E v` is a subsingleton is
rewritten as `HasUniquePlaceAbove E v`. The order isomorphism
`Langlands.Global.Harris.MackeyCompletion.intermediateFieldEquiv` of
the module `Langlands.Global.Arithmetic.HarrisProposition48CompletionComparison`
then writes \(S\) as
`completedField v w K` for a global intermediate field \(K\) of
\(E/F\). By `isGalois_completedField_iff`, \(K/F\) is Galois, and by
`finrank_completedField`, \([K:F]=[S:F_v]\). Uniqueness of the place
above \(v\) descends to \(K\) by `finitePlacesAbove_subsingleton`. The
place \(t\) is the restriction of \(w\) to the ring of integers of
\(K\), which lies over \(v\) by `under_liesOver`. The map
\(K_t\to E_w\) is an injective algebra map, so it is an isomorphism onto
its range, which is \(S\) by the definition of `completedField`. Its
value on elements of \(K\) is given by
`FiniteExtension.completionMap_coe`.

To check the membership criterion, write both \(K\) and \(S\) as
fixed fields of their fixing subgroups; \(E_w/F_v\) is Galois by
`isGalois_adicCompletion`. Under the isomorphism `autEquiv` of
\(\operatorname{Gal}(E_w/F_v)\) with \(\operatorname{Gal}(E/F)\) the
fixing subgroup of \(S\) is
the preimage of the fixing subgroup of \(K\)
(`fixingSubgroup_completedField`), and `autEquiv_apply` says that the
embedding \(E\to E_w\) intertwines the two actions. Thus an element of
\(E\) is fixed by the global subgroup exactly when its image is fixed
by the local one; injectivity of \(E\to E_w\) gives the converse
direction.

## Infinite places

The sum of local degrees `infiniteLocalDegree_sum`, with a single
place above \(v\), gives \([E:F]=[E_w:F_v]\). If \(S=E_w\), take
\(K=E\) with \(t=w\); every assertion is then immediate. Otherwise
\(w\) is ramified over \(v\), since an unramified place has
\([E_w:F_v]=1\) and then \(F_v=E_w\) has no proper intermediate field.
So both degrees are two, the prime degree forces \(S=F_v\), and we take
\(K=F\), with \(t\) the place \(v\) itself; it is the only place of
\(F\) over \(v\).

For the membership criterion, consider the preimage of \(S\) in \(E\),
an intermediate field of \(E/F\). It is proper. Indeed, if it
contained all of \(E\), then \(S\) would contain the images of all
simple tensors \(c\otimes y\) under \(F_v\otimes_F E\to E_w\), and
hence of all their sums. This map is surjective, by
`infiniteTensorMap_surjective` followed by projection to \(w\), so
\(S\) would be \(E_w\). Since \([E:F]=2\) is prime, the preimage is
the bottom intermediate field, which is the image of \(F\). Finally the
completion of \(F\) at \(v\) has degree one over \(F_v\), so it is
isomorphic to the bottom intermediate field \(S\) of \(E_w/F_v\). The
formula on elements of \(F\) follows from the compatibility of
completion with the inclusion \(F\to E\)
(`NumberField.LiesOver.completionMap_coe`).
