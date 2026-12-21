# Ordered transfer and the Aubert comparison

`OrderedAubertStatement` is a conditional form of the comparison in Xu,
Appendix A, (A.1), pp. 946–948, applied to the ordered factors in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Theorem 5.4.1, p. 102. In the
ordinary case compare Hiraga, *On functoriality of Zelevinski involutions*,
Theorem 1.5, p. 1627, and Theorem 6.6, p. 1643. The exponent here is the
split centre dimension in Xu's convention. Changing from Hiraga's rank
difference to this convention absorbs the relative sign.

## Hypotheses for the packet system

Fix a `LocalSystem` $L$, extension index $K$, degree bound $n$, an
`AubertFamily` $U$ at that bound and a co-tempered key $x$ of degree at
most $n$. Assume that $U.J$ is the duality of one family $M$ of models
on the table $L.\mathrm{table}(K)$. For each representative $s$ require
`OrderedCuts` for the actual transfer $L.\mathrm{transfer}(K)$ satisfying
`OrderedCuts.Inputs M`. This consists of the following conditions.

* On the selected component at $x$ and the identity components at both
  ordered keys, the individual model distributions have the signed
  induced-Jacquet expansions of `Models.Induction`. The outer case uses
  the full group of an even orthogonal row, with tests supported off the
  identity component. The normalized functors, measures and exponents
  are those of `LeviCharacter` and `LeviExpansion`.
* The row coefficients obey `LeviSubdivision.Rows.Signs`. The exponent
  for a target pair is the sum of its two exponents.
* `Realizes` identifies matching on supported tests with the specified
  orbital integrals. `PreservesSupport` and `Descent` give the component
  and orbital formulas for normalized constant terms in `OrderedLevi`.
* `SmoothTransfer` and `Lifts` give linear choices of matching Levi tests
  and simultaneous lifts for large central translates as in `OrderedJacquet`.
  In particular, the lifts require finite families of matched pairs on
  the groups, even for product-space tests on the Levis.

These conditions have to be verified for any given realization. The
statement does not assert that the structures of `LocalSystem` and
`AubertFamily` supply them automatically.

## Conclusion and relation to the consumer

At every $s$, suppose a finite virtual character $v$ transfers the ordered
product of $v_+$ and $v_-$ on all supported matching pairs. Then the virtual
Aubert character of $v$ on the same tests equals the product of the virtual
Aubert characters at zero of $v_+$ and $v_-$ on the two connected tests
transported to their keys. This is exactly
`(L.transfer K).EndoscopicAubert x U.J s` in `LocalAubertTransfer`, with
no restriction to the labels occurring in the chosen packet.

The intended reduction uses the component expansion and the unsigned
Jacquet sum, then the one-class induction comparison. For fixed tests,
weight a target pair by the product of its two Jacquet characters on their
constant terms. The weighted Levi identity turns the resulting signed
sum over Weyl classes into a sum over ordered pairs. Its factorization
and the two component expansions at zero yield the claimed product.
`AubertFamily.endoscopic_of_aubert` uses this conclusion together with
its separate change-of-key and original ECR2 hypotheses.
