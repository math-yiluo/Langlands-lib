# Recovering the standard data on the support of induction

`InitialRecoveryOnSupportStatement` gives the conclusion of
[InitialRecoveryStatement](InitialRecovery.md) for a table in which some
columns of unitary induction may vanish. This is the reconstruction of
Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4,
p. 398, in the conditional form used for AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Lemma 7.2.2(2),
p. 123.

Let $\sigma$ be reduced, with parameter $\phi$. Thus each occurring length
at least two has multiplicity one and vanishing full derivative. Assume
that the lengths in each class occurring at one are odd. Keep the
one-class standard module hypothesis `InitialStandardStep`, including
fixity of the discrete members. `InitialRecoveryRulesOnSupport` retains
the derivative criterion, full coefficients, zero-exponent rule, Aubert
transport, character restriction under induction and commutation with
induction from `InitialRecoveryRules`.

The change concerns a class in `initialGaps φ`, of positive even
multiplicity at length one and height zero. Its rank-one input is
[InitialRankOneOnSupport](InitialExchangeOnSupport.md). Removal must
still produce a smaller member from which the given member is induced
as a constituent. For a discrete source missing the class, splitting
and the alternating identity apply upon exhibiting a constituent in the
table. Removal supplies precisely this witness in the isolated exchange.
A zero column imposes no splitting condition.

The multisegment of the dual is `initialStandard φ`. The residual
parameter is `initialRest φ (initialPositive φ)`, which removes the
lengths $1$ and $2y+1$ for each positive height $y$ of a class with
positive even multiplicity at one. On every surviving label the generator
value changes sign exactly for classes in `initialEven φ`, including
those of height zero.
