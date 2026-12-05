# Complex conjugation of Rankin–Selberg factors of unitary pairs

`unitaryPairFactorConjugationProof` proves
`UnitaryPairFactorConjugationStatement`. For admissible unitarizable `π`,
`conjEquivSmoothContragredient` identifies `ConjSpace.rep π.representation`
with its smooth contragredient via an invariant positive Hermitian form.
Compact open subgroups of `GL_n(F)` are cofinal among open subgroups,
as required for the smooth dual equivalence. Conjugating the inverse
equivalence for `π'` and canceling double conjugation identifies the
conjugate of `π̃'` with `π'`.

At positive ranks this turns the pair `π' × π̃` into the exchanged conjugate
of `π × π̃'`. The two Langlands quotient comparisons give `P' = P.map
(starRingEnd ℂ)` and equality of the integer exponents of the epsilon
monomials. The epsilon comparison uses the actions of `-1` on `π̃` and `π'`.
Because `-1` is its own inverse, the contragredient action evaluates a
linear functional on `π(-1) v = c • v` and hence also acts by `c`.
The coefficient formula is therefore `a' = c^t c'^n conj a`.
In rank zero the two block-pair relations reduce to `False`.

The proof derives the formulas using the local integral and functional
equation of Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg
convolutions* (1983), Theorem 2.7, and the Langlands block product of
Henniart (2002), §2.8.
