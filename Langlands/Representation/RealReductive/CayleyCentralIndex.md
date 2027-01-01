# Counting components modulo the center

For a subgroup \(U\) of a topological group \(G\), `centralComponentIndex U`
is \([U:U\cap(G^\circ Z(G))]\). It is the relative index of the subgroup
obtained by adjoining the center to the identity component. As with
`Subgroup.relIndex`, an infinite index is recorded as zero. In the application
\(G^\circ\) has finite index and \(G^\circ Z(G)\le U\).

## The estimate for a translated family

Let \(H\) be normal of finite index, let \(HZ(G)\le U\), and let a unitary
representation \(\pi\) with scalar central action be an orthogonal sum of
\(m\) irreducibles. Suppose an orthogonal sum of \(t\) irreducibles of \(H\)
is embedded equivariantly and isometrically in \(\pi\) and its image is
orthogonal to its translates by all elements outside \(U\). Then
\[
t\le m[U:HZ(G)].
\]
The finite families count their summands with multiplicity.

Indeed `translatedSubfamily` in `CayleyStabilizerCount` gives an orthogonal
family of \([G:U]t\) embedded irreducibles of \(H\). Each embedding \(j\)
has image stable under \(HZ(G)\) by scalar central action. The compressed
action \(j^*\pi(g)j\) intertwines through \(j\), hence is multiplicative
and restricts to the original irreducible. Continuity follows by composing
continuous maps. `HasOrthogonalSubfamily.exists_sup_center` therefore keeps
the same number of orthogonal summands over the larger subgroup. Apply the
subfamily bound of `OrthogonalSubfamilyCount` to get
\([G:U]t\le m[G:HZ(G)]\) and cancel \([G:U]\).

## Application to induction at zero

Suppose the ambient real reductive group is of inner type, the parabolic
pair is cuspidal and the zero Levi coefficient is irreducible discrete
series. Assume a generating coroot family of length \(n+1\) and a fine
induction sum of length \(m\) at zero. For a normal subgroup \(U\) containing
\(G^\circ Z(G)\) and satisfying `HasComponentCartanBound`, the result is
\[
2^{n+1}\le m\,\mathrm{centralComponentIndex}(U).
\]
`BasicDataCentralCharacter` and `normalizedInductionCentralCharacter` supply
the scalar action. The generating family supplies the component constituent
and its connected sum via `CorootFamily.hasLimitSumAt`. The Cartan bound
implies the compact parameter stabilizer bound for the coefficient, so
`exists_orthogonalTranslates` supplies the required embedding for
\(H=G^\circ\). This gives the displayed lower bound on the length without
counting central components that preserve every embedded summand.
