# The common measured row at an inner occurrence

`DescentInnerRowsStatement` gives the inner case of
`DescentEndpoint.Evidence` on the row used for the two covering
calculations of MW VII.5.9. It is conditional on the geometric reductions,
the measured chart and transport statements, and the ordinary inputs
`DescentInner.Measurements`.

## Order of choices

Take `J := DescentInner.charts h M` once for the entire family of inner
diagrams. A presentation family $N$ realizing $J$ can be selected by
`DescentEndpointIdentityStatement` from an initial family. Here any
such $N$ is allowed. In particular the choice is made before specifying
a host, an occurrence or its two test functions. There is no `Below`
hypothesis. This is the order for the quasi-split inner case in VI.5.8.

Fix a parent pair $p$ and a summand `y : K.Triple p`. For a term
`t : K.J p B.Y B.π h₀` of the covering calculation take `y := t.val`.
The `Site K p y` keeps the raw image of that summand and its chamber
action. `D.Reads C`, the two based covers $X,Y$, the square of $T$, and
`GoodPlaces T V` are inputs at this same site. The quantification over
summands needs no inhabitant of a fibre. Repeated occurrences use the
same choice of measured data without being identified in the sum.

## Passage to the common pin

1. Apply `DescentRowAssemblyStatement` to the given square. The ambient
   pin, root folding, folded cover and profile statements are its inputs.
   `DescentInnerFactorsStatement` gives the unit factors on this realized
   row, including the case of an empty root system.
2. `DescentInnerCoversStatement` identifies the groups, replaces $Y$ by
   its pullback $Z$ and gives the identity triple $U$ on the first pin.
   The square for $X,Z,U$ has the original downstairs diagram. Applying
   row assembly again gives realized lifts at the same site. This square
   exhibits `OnImage U V`, and the fixed rational map gives `Identity U`.
   Together they give `J.uses U V`. The good set of places is retained.
3. `DescentInnerTransportStatement` supplies the specialization and
   preservation properties for the model `J.common` chosen at $U,V$.
   These data determine `W.raw` on the two original groups. For every
   pair `x : Pairs W.raw`, `W.row x` is the resulting term of `N.Row V`.
   It uses the equality `W.selected` of the presentation at $U,V$ with
   the designated presentation.

`W.Laws` gives `uses`, `Identity`, `Evidence` for the parent parameter
and `Diagonal` on the actual model. It retains the test pair and the two
Haar-normalized evaluations separately. Equality between the evaluations
can then use the first clause of `DescentEndpointStatement`. Constructing
the germ pair from the original test and verifying the two covering
formulas still require the covering inputs. This argument neither assumes
nor proves comparison for a nonidentity triple at the host dimension.

## Sources

This is a derived application of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue* (2016).

* `moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.1 (1), p. 376,
  and III.6.3, p. 383, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.5.6, pp. 698–699,
  VI.5.8, pp. 703–704, VII.5.2 (1), pp. 814–816, and VII.5.9 (1), pp. 830–831,
  SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
