# Two centralizer normalizations for weighted Lie sums

`CompactLieMeasureStatement` compares the mass-one convention
`LieSumData.Measures.Standard` with reduction Haar measure on a
common torus. The comparison is derived from the quotient convention
of Halleck-Dubé, Definition 16.1 and Remark 17.7, and the positive
subgroup normalization of Waldspurger, *Endoscopie et changement de
caractéristique*, §3.1.1, formula (1).

Let \(D\) be a weighted Lie sum with Hausdorff ambient group and
regular two-sided ambient Haar measure. Identify the rational points
of a torus \(T\) with each stabilizer by topological group
isomorphisms \(f_c\). Write \(K\) for the rational common norm
kernel of \(T\), \(P\) for its positive subgroup, and set
\[
  h=[K:P]\operatorname{reductionMass}(e)
\]
in the character chart \(e\).

The number \(h\) is positive. There is a unique compatible family of
stabilizer and quotient measures assigning mass one to the largest
compact subgroup of each stabilizer. For any reduction Haar measure
\(dt\) on \(T\), this condition is equivalent to obtaining the
stabilizer measures from \(h^{-1}dt\) by the maps \(f_c\).

Let \(m\) be this family and \(n\) the one obtained from \(dt\).
Passing from \(m\) to \(n\) multiplies each stabilizer measure by
\(h\) and each quotient measure by \(h^{-1}\). For every positive
ambient scale \(a\) and class \(c\), the facet term computed with
\(m,a,h\) equals the unit term computed with \(n\). In particular,
for any complex class weights \(w\), the unit class sum satisfies
\[
  D.\mathrm{value}(n,w)=h^{-1}D.\mathrm{value}(m,w).
\]
The ambient Haar measure and the real measure defining the weight
are fixed in this last equation.
