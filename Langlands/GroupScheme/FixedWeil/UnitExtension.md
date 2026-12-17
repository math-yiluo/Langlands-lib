# Extending coefficients in fixed Weil points

Let \(B\) be an \(R\)-algebra with a group action and \(X\) a character
lattice with an action of the same group. For a map \(i:A\to C\) of
\(R\)-algebras, `extendUnit` is the induced map
\[
    (B\otimes_R A)^\times \longrightarrow (B\otimes_R C)^\times.
\]
These maps respect composition and commute with the action on the cover.
Flatness of \(B\) over \(R\) and injectivity of \(i\) imply injectivity
on units by tensoring the underlying linear map.

The lemma `mem_range_map_iff` uses injectivity on units to lift a fixed
Weil point over \(C\). It suffices to lift each of its character values.
Uniqueness implies multiplicativity and equivariance of the resulting map,
so it is a fixed Weil point over \(A\).

Given a second map \(j:D\to C\), `FactorsUnits B i j` says that every
unit over \(C\) has the form \(j(y)i(z)\), writing \(i,j\) also for the
maps on units. Suppose \(\sigma\) is an endomorphism of \(C\) with
\(\sigma j=j\) and \(\sigma i=i s\) for an endomorphism \(s\) of \(A\).
Then
\[
  (j(y)i(z))^{-1}\sigma(j(y)i(z))=i(z^{-1}s(z)).
\]
By the lifting lemma, `FactorsUnits.ratio_mem_range` places the ratio
of a fixed Weil point and its transform in the image of the points over
\(A\). This argument only requires a factorization of individual units.

The application is the normalized group of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.8, pp. 48–49. Here \(A\) is a power series
ring over an extension field, \(C\) its Laurent series field and \(D\)
the Laurent series field over the ground field. The ratio describes a
change of frame by a positive loop.
