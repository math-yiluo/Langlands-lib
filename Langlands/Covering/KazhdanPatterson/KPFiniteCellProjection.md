# Simultaneous projection on finite competitor sets

`KPCellCompetitor` bundles a genuine smooth object with admissibility and
irreducibility. Fix an ordinary tuple $z$, a set $S$ of ordinary automorphic
objects in the $p$-adic model and a set $T$ of genuine competitors on the
cover. `IsKPFiniteCellProjection` requires an anti-genuine covering test and
orbital matching of the two tests, with the following trace identities for
arbitrary Haar measures.

* For $A\in S$, the ordinary trace on the transported model is $\mu(I)$
  when $A$ has the spectrum of $z$, and zero otherwise.
* For $X\in T$, the covering trace is
  $|\mu_n(F)|\,\nu(\widetilde I)$ when $X$ lifts to the transported ordinary
  tuple series, and zero otherwise.

Here $I$ is the cell level, the inverse image of the diagonal subgroup under
reduction, and $\widetilde I$ its split lift.

`exists_kpFiniteCellProjection` constructs such tests for finite $S,T$ in
the characteristic-zero twisted Steinberg model with normalized integral
splitting, tame degree, rank at least two and Mezo assumption one. The tuple
series must be irreducible and have an irreducible genuine tame tuple model
lifting to it. Given an order-one uniformizer, the proof deduces oddness from
the rank-two clause and the central coprimality from the full-rank clause.
The cell level lies in the integral subgroup by the principal level bound.
Take the union of the exponent sets of the two families. It is finite, so
`exists_kpCellInterpolation` gives one coefficient system on strict weights.
The resulting interpolated tests match. `IsKPCellInterpolation.spectrum_trace`
computes the ordinary traces, and `IsKPCellInterpolation.cover_trace` with
`kpCellProjection_covered` computes the covering traces. The choice of
coefficients uses the competitor sets through the exponent union and is
independent of Haar measures. The identities impose no condition on other
competitors.
