# The integral for a single parabolic

`Realization.Parabolic.integral` gives the left side of Lemma 5.4 in
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, p. 1792. The definition uses the charts and
normalizations of `FacetAveraging`.

## Geometric and measure data

In a realization of \(M\subset G\), `Realization.Parabolic` specifies
\(M\subset L\subset Q\subset G\), with \(Q\) a rational parabolic
and \(L\) its Levi. The embedding through \(L\) agrees with the original
one. The charts restrict along the two Levi inclusions. The common root
labels \(T,q\) are the roots of \(L,Q\), respectively. For \(Q\) these
are identified by the image of its geometric Lie algebra, including the
whole toral part. `U` is the unipotent radical of \(Q\), and `unipotent`
maps its rational points into \(G(F)\).

`heightVector` expresses the Iwasawa height for \(Q\) on the flat
\(\mathfrak a_L\) by inverting evaluation on rational characters. The
model compact in \(G(F)\) used for this height has mass one for \(dx\).
Its intersection with \(L(F)\) is the model compact for the Haar measure
defining \(da\) on \(T_z(F)\backslash L(F)\). Here \(T_z(F)\) denotes the
stabilizer of the image \(z_L\) of the orbit parameter in \(\mathfrak l\).
`OrbitMeasure` normalizes the largest compact subgroup of that stabilizer
to mass one.

## Face weight and integral

`Chambers` selects the rational parabolics \(P\) of \(G\) with Levi
\(M\) and \(P\subseteq Q\) by inclusion of subgroup functors. For
\(a\in L(F)\) and \(g\in G(F)\), `vertices` projects the negatives of
the heights \(H_P(ag)\) orthogonally to \(\mathfrak a_M^L\). It then
subtracts the projected vertex of the first parabolic in the full list.
That parabolic need not lie in \(Q\). Every projected vertex changes by
the same translation under left multiplication by an element of \(M(F)\),
as `LocalParabolics.vertex_mul` shows. Thus the differences descend to
the stabilizer quotient when the stabilizer lies in \(M(F)\). Translation
preserves Euclidean volume, so `weight` takes the hull volume in this
relative flat to give \(v_M^Q(ag)\).

Let \(K_v\) be the compact at the test position, \(n\in G(F)\), and
\(f\) the inflation of the grade function. Put \(g=b n x\) inside the
integral, writing group embeddings implicitly. For a measure \(db\) on
the radical, the formula is

\[
 \frac{\Delta_G(z_G)^{1/2}}{\operatorname{vol}_{db}(U(F)\cap nK_v n^{-1})}
 \int_{K_v}\int_{T_z(F)\backslash L(F)}\int_{U(F)}
 f\bigl(\operatorname{Ad}(g^{-1})\,d\iota_L
       (\operatorname{Ad}(a^{-1})z_L)\bigr)
 v_M^Q(ag)\,\chi(H_Q(nx))\,db\,da\,dx .
\]

`test` descends the displayed evaluation to the quotient using the
stabilizer identity. `radicalMass` computes the denominator by inverse
image in \(U(F)\). The measure argument is unrestricted in the definition.
Lemma 5.4 uses Haar measures. The integrals use Lean's Bochner convention,
and this definition alone supplies no integrability result.
