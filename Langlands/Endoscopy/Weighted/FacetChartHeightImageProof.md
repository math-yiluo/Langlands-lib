# Proof of the chart height image formula

`Langlands.Endoscopy.Weighted.Facet.chartHeightImage` proves
[the image statement](FacetChartHeightImage.md) by computing the rational
Kottwitz target in the chart and evaluating its representatives on
rational characters. The input for realizing a fixed class by a rational
point is the surjectivity assertion of `Geometry.Building.Kottwitz.chamber`.

Let \(I\) be inertia, \(U\) the maximal unramified extension, and
\(\Gamma=\operatorname{Gal}(U/F)\). With the notation of the
[chart lattice calculation](FacetChartFundamental.md), write \(q:Y\to\pi_1(G)\)
for `toFundamental` and \(p\) for the projection to inertia coinvariants.
The signed map `heightClass` is
\[
  H:Y\longrightarrow\pi_1(G)_I,\qquad H(\mu)=-p(q(\mu)).
\]
It is surjective by lifting the negative of a class through \(p\) and \(q\).

## Relations and fixed classes

Let \(\Delta\) consist of the differences \(\mu\circ t(\tau)-\mu\)
with trivial residue action. For any realizer \(\sigma\) of such a \(\tau\),
the image of the difference under \(q\) is
\(\sigma^{-1}q(\mu)-q(\mu)\), with \(\sigma^{-1}\in I\).
Conversely, given \(i\in I\) and \(y\in\pi_1(G)\), lift \(y\) to \(\mu\)
and take the operator realized by \(i^{-1}\). This gives \(iy-y\) in
\(q(\Delta)\). Thus \(q(\Delta)\) generates exactly \(\ker p\).
Pulling the image of the span back along \(q\) adds \(\ker q=Q^\vee\).
Converting the integral span to additive subgroup closure proves
`heightClass_ker`, namely \(\ker H=\mathrm{relations}\).

By `inertiaGammaRepresentation_restrict`,
\(H(\mu\circ t(\tau))\) is the translate of \(H(\mu)\) by
\(\sigma^{-1}|_U\). These restrictions exhaust \(\Gamma\) by
surjectivity of restriction and existence of the corresponding tame
operators. Hence `fixed_class_iff` says that \(H(\mu)\) is fixed if and
only if every transport difference lies in \(\ker H\).

## Evaluation and the two implications

Suppose the rational Kottwitz invariant of \(g\) has underlying class
\(H(\mu)\). If \(\nu\) has chart coordinates \(\mu\), then \(-\nu\)
represents this invariant. Applying the [character order formula](FacetKottwitzPairing.md)
to \(-\nu\) and using the definition of `valuationHeight` gives `height_eq`,
\[
  \operatorname{valuationHeight}(g)(\psi)
  =-\operatorname{ord}_F(\psi(g))
  =\mu(\operatorname{restrict}(\psi))
\]
in \(\mathbb R\).

* Given \(g\) with the prescribed heights, lift its Kottwitz class to
  \(\mu\) by surjectivity of \(H\). Fixedness gives the difference
  condition. Every transport-fixed character killing the coroots is a
  restriction by `exists_restrict`. The height identity on such a lift
  gives \(l(\chi)=\mu(\chi)\) by injectivity of \(\mathbb Q\to\mathbb R\).
* Given \(\mu\) satisfying the two lattice conditions, \(H(\mu)\) defines
  an element of \(\pi_1(G)_I^\Gamma\). Rational Kottwitz surjectivity
  gives a point \(g\) above it. Each restriction is fixed by `fixed_restrict`
  and annihilates the coroots by `LeviHeight.restrict_coroot`, so agreement
  of \(l\) and \(\mu\) there gives the required height for every \(\psi\).

Both implications use only the values of \(l\) on the indicated characters.
The rational direction and root vanishing hypotheses specify the domain
of the statement and require no further argument in this proof.
