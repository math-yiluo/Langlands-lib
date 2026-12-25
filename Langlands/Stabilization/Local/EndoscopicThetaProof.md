# Proof of the identities for the first endoscopic sum

`EndoscopicFamily.endoscopicTheta` proves `EndoscopicThetaStatement`, the
orbital quotient formulation of Mœglin–Waldspurger, vol. 2, VIII.3.1 (1)–(3)
and VIII.3.2, pp. 961–962.

Evaluate the sum of linear maps at a class. `StableSystem.descends_iff`
permits replacing each transfer by the stable projection of any lift. For a
map covered on ordinary inputs, apply its two identities to the chosen lift
and project back by `StableSystem.proj_lift`. This proves `Covers.stable`.

To commute a height action with a transfer, test against each determining
regular evaluation. `Matching.IsTransfer.eval_apply` writes this as a finite
sum on the support of the matching row. On each term the input multiplier is
the output multiplier, which therefore factors out of the sum. The resulting
transfer identity and `Covers.stable` give (3) by linearity. For an
automorphism, the transferred element after transport has the required
matching evaluations and so equals the transfer at the permuted index.
Reindex the sum by this permutation and use the equality of coefficients,
as in vol. 1, II.1.13, p. 232.

Finally `StableSystem.subtract_apply` cancels the proper terms in the
principal sum. After this cancellation the height and invariance assertions
follow directly from those of the ordinary row and its stable projection.
