# Pullback of the invariant diagonal to a proper datum

`ProperDatumGermDiagonalStatement` treats the proper datum case of
Arthur, *A stable trace formula III*, §3, pp. 35–38, (3.5)–(3.7).
It uses (3.4) and the relation between the two forms in *A stable
trace formula I*, §6, pp. 83–84, (6.2)–(6.3), with weighted descent
included in `ComparisonInputs`. This gives a conditional route to the
top germ comparison and (3.7) on the full space of ambient tests.

Over a nonarchimedean local field of characteristic zero take an inner
triplet, comparison data \(C\) for the Levi \(M\) and centres \(D,U\)
on \(M\) and the ambient group. Assume that for each ambient orbital
test class \(f\) the defect \(E=I_M^{\mathcal E}-I_M\) satisfies
\(E(x)(f)=E(D.\mathrm{ordinary}(x))(f)\) eventually on the
equisingular filter at \(D\). Assume `FibreGermMap` for the stable
fibre data at every Levi datum and `RationalGermCuts` at \(D\).
These are the matching, parameter and rational orbit hypotheses
used to transfer the filter.

Fix a Levi datum \(e\) whose parameter is outside the specified centre.
Let \(\tau\) denote transfer on distributions and \(S\) the
`properDatumIntegral`, the invariant integral after \(\tau\) minus
the individual weighted sum. Let \(V\) be the inverse image of
\(D.c\) and \(\Omega\) that of the equisingular values. Write \(p\)
for the Shalika projection at \(V\), \(K\) for the equisingular
filter there with allowed values \(\Omega\), and \(W\) for the
geometric distributions at \(V\).

* \(S\) has a weighted expansion with lower term \(S\circ p\) and
  top map zero. Any expansion with that lower term and top supported
  over \(U.c\) has top eventually zero **as a distribution** on \(K\).
  Thus if the top is `properDatumGerm` for maps \(g,h\), the weighted
  sum of the \(h_j\) agrees with \(g\circ\tau\) on whole nearby
  allowed stable fibres. `ProperDatumGermExpansionStatement` gives
  hypotheses producing just such an expansion from the individual
  terms after intermediate cancellation.
* \(W\) is the sum of the stable fibres over \(V\). A linear choice
  \(\epsilon f\) of test represents \(S(\cdot)(f)\) on \(W\),
  eventually on \(K\), and on each whole allowed fibre sufficiently
  near each point of \(V\).
* Eventually on \(K\), \(S(\delta)(f)=S(p\delta)(f)\). For any
  finite basis \(b\) of `D.distributions` this value is the sum of
  the coordinates of \(D.\mathrm{ordinary}(\tau\delta)\) times
  \(-E(b_j)(f)\). For nearby permitted regular rows the formula
  in a finite basis of \(W\) uses the coordinates of \(p\delta\)
  times the values of \(S(\cdot)(f)\) on that basis.
* If the permitted regular locus detects the germ at \(V\), eventual
  representation there by any test class is equivalent to representation
  on all of \(W\). Detection is a separate assumption.
