# A common pullback on the Lie grade of paired apartments

`facetAcross` applies `facetAcross_of_pairedMove` to `facetPairedMove`.
Admissibility gives tame positions \(v,w\) and a depth \(d\) whose denominator
is prime to the residue characteristic. Given a rational move in the first
field, `facetPairedMove` supplies moves \(n,n'\) in the two fields. Their
inverse adjoint actions take vectors with equal leading terms in the
conjugate charts to vectors with equal leading terms in the original charts.

The reduction `facetAcross_of_pairedMove` takes the additive equivalence
\[
  \tau : s.\mathrm{grade}(w,d) \longrightarrow t.\mathrm{grade}(v,d)
\]
induced by \(n^{-1}\) in the first field, using `Chart.CarriesTo.exists_gradeEmbedding`.
To check the action of \((n')^{-1}\), take a vector in the second conjugate
lattice with leading term \(a\). By `descent`, the leading map on the first
conjugate lattice has range \(s.\mathrm{grade}(w,d)\), so there is a vector
there with the same leading term \(a\). The comparison for the paired moves
identifies the leading term after the second pullback with that after the
first, namely \(\tau(a)\). The lattice equivalence for \(n'\) gives the
remaining condition of `GradeEmbedding` in the second field.
