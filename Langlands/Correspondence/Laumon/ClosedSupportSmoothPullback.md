# Exceptional inverse image with closed support under smooth pullback

Consider a cartesian square of separated finite-type schemes over a field
of prime characteristic different from \(\ell\). If the vertical maps are
closed immersions and the ambient pullback map is smooth, the exceptional
base-change map on bounded constructible \(\overline{\mathbf Q}_\ell\)
complexes is an isomorphism.

The proof uses the localization triangle for the open complement of the
closed immersion. Its first term is a closed pushforward, by vanishing
on the complement. The third term is the ordinary pushforward of the
restriction to the open complement. Ordinary smooth base change identifies
its pullback with the corresponding open pushforward on the new scheme.

The Hom groups from a closed pushforward to the open pushforward and its
shift by minus one vanish by adjunction and disjointness. Thus the closed
terms in the two triangles identify the exceptional exchange as an
isomorphism. The proof uses the abstract mate criterion from
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Closed`
and ordinary smooth base change from
`WeilConjectures.TraceFormula.Specialization.SmoothBaseChangePadicAlgCl`.
