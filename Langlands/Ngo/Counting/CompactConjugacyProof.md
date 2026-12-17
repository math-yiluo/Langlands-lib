# Conjugacy of proper pullbacks on geometric compact supports

`Langlands.Ngo.Counting.compactConjugacy` proves `CompactConjugacyStatement`.
The comparison is internal to the compactly supported cohomology of
`GeometricCompact`. It combines the functoriality proved in
`GeometricCompactProof` with the compactification and adjunction formulas
of `WeilConjectures`.

Let \(s:K\simeq L\) be the given isomorphism of separably closed fields of
positive characteristic different from \(\ell\). Put
\(b=\operatorname{Spec}(s)\) and let \(R\) be `Over.map b`. Thus \(RY\)
has the same underlying scheme as \(Y\), with structure morphism followed
by \(b\). Write \(C_X\) and \(C_Y\) for the two compact units, obtained by
applying the derived direct image with compact support to the respective
tensor units. All functors on complexes below are derived.

## Factoring the structure morphism

Let \(a_Y:Y\to\operatorname{Spec} L\) be the structure morphism and let
\(p:R(\operatorname{Spec} L)\to\operatorname{Spec} K\) be the structure
morphism of the restricted point. On schemes \(p\) is the identity followed
by \(b\), so it is proper. Composition of lower shrieks for \(R(a_Y)\)
and \(p\), followed by proper comparison for \(p\), gives
\[
 C_{RY}\simeq p_! C_Y\simeq p_* C_Y.
\]
The first isomorphism uses `splitIso` in the inverse direction. The
composite is `pushUnit`.

To compare proper pullbacks, the proof checks the coherence maps of this
factorization. The functor \(R\) leaves the underlying scheme maps unchanged.
`refine_res` expands the refinement comparison into the exchange map and
the identity and composition isomorphisms. The pullbacks, adjunctions and
extension by zero in that expression reduce to the same scheme data over
either base. `compare_res` uses the two projections from a common refinement
to compare any two compactifications. `comp_res` computes both lower-shriek
composition isomorphisms with the same triangle of scheme compactifications
and uses `compare_res` on its three sides. `proper_res` specializes the
comparison to the trivial compactification of a proper morphism.

For a proper endomorphism \(g\) of \(Y\), `point_res` applies associativity
of composition to \(R(g),R(a_Y),p\), using \(R(a_Y)\circ R(g)=R(a_Y)\).
The lemma `pull_res` expands `compactPullback` into the adjunction unit,
proper comparison and composition. Naturality moves these maps and the
monoidal unit comparison through `splitIso`. Finally, naturality of
\(p_!\simeq p_*\) gives `pushUnit_map`.

The scheme isomorphism in the statement defines a morphism \(E:RY\to X\)
over \(K\). Its pullback on compact units is invertible by
`isIso_compactUnitMap`. Compose it with `pushUnit` to obtain
\(T:C_X\simeq p_*C_Y\). If \(E\circ R(g)=f\circ E\), contravariant
functoriality (`compactUnitMap_comp`) and `pushUnit_map` give
\[
 T\circ f^*=p_*(g^*)\circ T.
\]
`ambientTransport_map` carries this identity into the ambient derived
category by the full subcategory inclusion.

## Transporting the source of graded Hom

A scalar acts on a regular module by multiplication by a constant section.
`constants` uses naturality and the unit law for the monoidal comparison of
pullbacks from the point. With `restrictEnd_regularEndRingHom` this shows
that the regular module isomorphism for pullback intertwines multiplication
by the same scalar (`scalarUnderived`).

`scalarDerived` identifies `pointScalar` with this multiplication map placed
in degree zero. The inverse equivalence on endomorphism rings in the
definition cancels with the inclusion, and the unit map for the localization
from the homotopy category is the identity. The comparison of derived
pullback with the functor induced by exact pullback gives `pullSingle` on
degree-zero complexes. Its naturality and then naturality of the comparison
with shifts give an isomorphism
\[
 u_n:\mathbf 1_L[n]\simeq p^*(\mathbf 1_K[n])
\]
intertwining the shifted scalar maps (`pullShift_scalar`).

For \(n=-i\), a class is represented by a morphism
\(x:\mathbf 1_K[n]\to C_X\). Postcompose with \(T\), take the adjoint
under \(p^*\dashv p_*\), and precompose with \(u_n\). Each step is
bijective. Additivity follows from additivity of pullback and composition.
Scalars in `gradedHom` act by precomposition, so naturality of adjunction in
the source and `pullShift_scalar` give `PadicAlgCl ℓ`-linearity.
Naturality in the target and the identity for \(T\) give
\(t(f^*x)=g^*t(x)\). The construction of \(t\) uses only the given
isomorphisms and the degree, so it works for every conjugate pair at once.
