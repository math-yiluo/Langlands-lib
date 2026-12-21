# One cover presentation for the two inertia cases

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 154–155 and §6.1, p. 158, expands the transfer sum using the
centralizer of the compact part and rational classes on a cover. A
`CoverPresentation Q q` collects the common geometric inputs to the two
calculations at one regular argument `q` of the induced datum `Q`.

The twisted unit and Levi have an exponential decomposition. The chosen
centralizer has a model, Levi, cover, arrangement, torus model and cells.
The surviving classes come with an alignment of their refinements with
common representatives. On these classes the presentation requires twist
and class charts, Jordan points, level conditions and compact volume one
on the stabilizers. `Level.Evaluation` gives the original distribution
on each compactly supported locally constant test by a quotient integral
in the measures of the orbit pair. `MatchedFamily` records the pointed
comparison of transfer factors. These are inputs to the reduction.

`ForMeasures` ranges over height data and measures with the normalization
of the specified charts. The two specializations use the following facts.

* `Ramified` requires ramified origins and integral changes of variables
  at each face. `cancellation` gives the finite family grouped over the
  original transfer terms with cancellation in every row. Its index set
  is the product of twists and faces.
* `Barred` requires the normalization of the matched factors and comparison
  charts to the ordinary Lie data. `groups` gives a grouping on the
  prescribed barred rows of these data.

Both proofs use `InducedRegular.comparison` with `unitEvaluation` and
`movingOrder`, and `RationalLie.coverLieProjection`. They specialize
`ramified_descent` and `barred_descent`, respectively. Closedness of
toral orbits, the central product reduction and the comparison of torus
measures on the cover remain explicit theorem hypotheses. Neither result
asserts existence of the presentation or either set of comparison charts.
