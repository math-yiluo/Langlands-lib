# Rational translations on torus positions

This is a step in the local calculation for the one-dimensional case in
Halleck-Dubé, Lemma 16.21, pp. 159–160. Under the hypotheses of
`PoleCoordinates`, suppose the toral coordinates belong to the inertia
fixed field and the exceptional root has valuation one. For a normalized
family, `count_of_ne` proves
\[
  c\in\operatorname{baseSupport}(b),\quad c\ne c_{\rm dist}
       \quad\Longrightarrow\quad \operatorname{baseCosetCount}(b,c)=1.
\]
This implication leaves open which other classes occur.

For a rational class \(c\), choose a torus representing the stabilizer
of its endpoint. `translation` transports the section of its group of
rational character orders by extension and conjugation by the change of
coordinates for \(c\). Write \(K\) for the integral Levi subgroup over
the inertia fixed field.

* A rational point carried into the pinned torus stabilizes the endpoint,
  by equivariance and injectivity of Lie algebra extension. On the
  stabilizer torus, `exists_representative` removes a section element
  with all the prescribed orders. The remainder belongs to the common
  norm kernel. This subgroup is compact, so `chart_compact` puts its
  image in \(K\).
* A torus element intertwining the offset of \(c\) with itself modulo
  units can be corrected within its right \(K\)-coset to intertwine
  exactly, by `lift_intertwiner`. The equation `intertwine_iff` then
  supplies a rational point in the original coordinates. The preceding
  argument yields a translation in the prescribed coset.
* For torus positions \(a,a'\) in class \(c\), `ratio_of_torus` gives
  precisely this condition on \(a(a')^{-1}\). Commutativity in the
  pinned torus gives \(a\in t a'K\) for a translation \(t\).
  If \(c\ne c_{\rm dist}\), `torus_of_ne` supplies torus representatives
  for all positions. Support supplies one such representative, which
  therefore suffices for `CosetRepresentatives` with a singleton index.
  The fixed-position count gives the formula above.
