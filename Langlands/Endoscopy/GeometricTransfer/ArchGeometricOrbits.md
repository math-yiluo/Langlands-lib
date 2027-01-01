# Rational orbits over a geometric semisimple class

For a connected reductive group over an `RCLike` field and a twist of finite
geometric outer order, `geometricRepresentatives` gives `OrbitRepresentatives`
for the rational points of the geometric class of a twisted semisimple element.
The lists for the unipotent parts are included. In particular
`OrbitRepresentatives.finiteOrbits` applies to the entire inverse image under
semisimple part. This supplies the finiteness needed for geometric support in
Mœglin–Waldspurger, vol. 1, I.5.2, p. 121. Geometric conjugacy here means
conjugacy over the algebraic closure.

## Passing to rational representatives

`local_finite_h1` applies `LocalDuality.innerFormH1Finite` with trivial twisting
cochain to an affine group of finite type over a characteristic-zero local
field, allowing the archimedean cases up to field isomorphism. The group may be
disconnected. The coefficient equivalence and `continuousFiniteRecovery`
convert a cocycle in rational coordinates on the base change into a locally
constant affine-point cocycle. This gives finitely many comparison functions
$r_i$. Keep the indices attained by actual cocycles, choosing a cocycle $d_i$
and a change of trivialization $t_i$ at each. If $c$ compares to $r_i$ via $g$,
then it compares to $d_i$ via $t_i^{-1}g$. Reindexing this finite family gives
`HasFiniteGaloisH1` with cocycles as representatives.

Apply this result to the full fixed group from `exists_centralizer_model`.
`StableRepresentatives.exists_finite_family` then gives a finite family of
rational points covering the geometric class under rational twisted conjugacy.
`geometric_semisimple` transports an invariant Borel pair by the inverse of the
inner automorphism attached to a geometric conjugator. Thus every member of the
class is semisimple. `OrbitRepresentatives.ofSemisimple` completes the family
by the unipotent representatives in the twisted centralizers.
