# A terminal functor for each inducing occurrence

`TerminalActionStatement` gives two steps in the passage from the Aubert
comparison to packet splittings. They are internal consequences of the
comparison formalism motivated by AGIKMS, Lemma 6.3.2 and Appendix B.3.

## The component equation

Let \(M\) compare the restricted inductions and let \(F\) be a functor on
smooth representations of the full group. `Outside` requires a natural
identification of the restriction of \(F(\sigma)\) with the restricted
duality in \(M\). On the other component the resulting map must intertwine
the distinguished involution up to a specified character. The comparison
subgroup must contain the index-two subgroup in its image. The character
may be trivial, or the quotient character when the target \(\rho\) has
two exchanged supports.

Under stability of the restricted category under retracts, the statement
concludes that the transported endomorphisms extend to full-group maps.
It also gives `Total`, an equivalence of \(F(\sigma)\) with \(\rho\) or
with its quotient twist in the exchanged-support case. This second
alternative remembers the support projection.

## Passing to the packet

`Induces` uses the same full-group terminal models for all occurrences,
with the prescribed map on irreducible labels. For each residual occurrence
it allows a separate additive functor, as the terminal degree may vary.
It requires smoothness of the tempered induction, `Total` for the transported
induction, and agreement with the terminal models on irreducible
representatives embedding into that induction. Labels move along the
equality of the two group indices used in `Swap.old`.

The conclusion `InductionImages` holds for every set of counts and every
splitting. These hypotheses concern the functor and full inductions and
do not specify maps of the individual summand ranges. The statement does
not construct the terminal models or establish the outside equation.
