# Continuation of twisted trace vanishing from the tempered spectrum

`Langlands.BaseChange.twistedDistribution_eq_zero_of_tempered` shows that
vanishing of the irreducible tempered twisted traces of a Schwartz–Bruhat
function on `GL_n(E)` implies vanishing of all its irreducible admissible
twisted traces. The local field `E` has characteristic zero, the rank is
positive, and the twisting field automorphism acts entrywise and has finite
order. The hypotheses and conclusion allow independent carrier universes.

The proof applies `stableLanglandsTraceSpan` to the kernel of evaluation
at the test function, lifting the carrier with `SmoothRep.universeLift`.
For each tempered Langlands datum the trace on its unramified family is a
Laurent polynomial by `unramifiedFamilyTrace_regular`. On the unitary
torus, `norm_determinantUnramified` and `isTemperedModCenter_unitaryTwist`
give tempered twists of the individual blocks. Their normalized product is
irreducible and tempered by `normalizedProduct_irreducible_tempered`.
`nonempty_familyInduced_equiv` compares that product to the family used
in the Laurent polynomial. `exists_irreducible_smoothRep_equiv_of_separable`
realizes the induced representation in the universe of the vanishing
hypothesis. At each equivalence, admissibility, irreducibility and
temperedness pass to the equivalent representation, and
`SigmaIntertwiner.transport` and `twistedDistribution_eq_of_equivalent`
preserve the trace.

`Plancherel.finiteLaurent_eq_zero_of_eval_unitary` gives the zero Laurent
polynomial, so `standardTrace_eq_standardFamilyTrace` yields vanishing at
the real powers of the datum. The standard traces lie in the evaluation
kernel, and the spanning theorem gives the required vanishing.
`CharZeroLocalField.topologicalData` applies the p-adic argument using the
original field, topology and valuation.

This is the spectral argument of Henniart–Lemaire, *Changement de base et
induction automorphe pour GLₙ en caractéristique non nulle* (2011), II.5.14,
Proposition 1 (1), printed pp. 114–115, applied to a test of compact support
on the group. The local traces vary over every central character.
Source ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
