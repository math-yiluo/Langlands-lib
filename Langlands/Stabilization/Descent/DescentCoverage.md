# From early hosts to the exceptional auxiliary calculation

In the simultaneous induction of Mœglin–Waldspurger, vol. 2, VI.5.8,
pp. 703–704, the particular triplets at dimension $n$ are available for
the proof of VI.5.6 at cost $n$. `DescentCoverageStatement` formulates
their use in VII.9.7, pp. 931–932, via VII.3.5–6, pp. 792–794, and
X.8.5(1), p. 1247.

An `Occurrence` records the set of places, a system and one index in it.
`Realized H q` means that some host of the family has precisely this
occurrence at one of its admissible levels. Equality of the underlying
occurrences allows different expansions in global parameters. Assuming
`H.Ready n`, there are three conclusions.

* A realized occurrence preceding cost $n$ satisfies geometric comparison
  at every class.
* For a system whose particular occurrences are realized and have dimension
  at most $n$, `ExceptionalVI54Statement` holds for every parameter expansion.
  No coverage of its other occurrences is required.
* For a single auxiliary calculation `L` with `L.rank ≤ n`, require only
  that its distinguished occurrence be realized. Centre compatibility there,
  rational localization for the system and endoscopic localization give
  parameter equality at `L.z`. For any charts and comparison satisfying the
  corrected identity, the difference of the two evaluations then vanishes
  on every auxiliary test.

The third conclusion supplies the cancellation in VII.9.7. It leaves the
construction of the corrected identity and the passage from the auxiliary
tests to general tensor correspondence separate.
