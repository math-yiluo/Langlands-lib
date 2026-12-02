# The self-pair scalar at equal parameters

`rankOneNormalizingScalar Λ E` is the meromorphic normal form of
`Λ(s) / (Λ(s + 1) E(s))`, with the convention that the completed functional
equation for a self-pair reads `Λ(s) = E(s) Λ(1 - s)`.

Suppose `Λ` has the completed pole profile with simple poles at zero and one,
and `E` is a holomorphic unit. Set `G(s)` to the entire regularization of
`s(s - 1) Λ(s)`. The pole-clearing factor is fixed by `s ↦ 1 - s`. Hence
`G(s) = E(s) G(1 - s)` as a punctured germ at zero, and continuity gives
`G(0) = E(0) G(1)`. The value `G(1)` is nonzero by the simple pole at one.

On the punctured germ the normalized quotient equals
`(s + 1) G(s) / ((s - 1) E(s) G(s + 1))`. The latter expression is analytic
at zero since its denominator there is nonzero, and its value is `-1`.
The proof transfers this regular value to the meromorphic normal form.

This is the scalar in the equal-factor interchange of Mœglin–Waldspurger
§II.1 (4). The assertion that the corresponding normalized intertwining
operator acts as the identity on the induced representation is an operator
input to the cancellation in §III.2.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.1 (3)–(4), p. 644 (PDF p. 41), and §III.2, p. 655 (PDF p. 52).
