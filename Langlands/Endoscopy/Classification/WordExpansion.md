# Finite length from the unit intertwining trace

For a presentation $p$ of a local parameter $x$, `UnitExpansion` equates the sum of the ordinary characters of the parabolic inductions from the residual packet with the sum of the characters of the packet at $x$. Both sums count occurrences, so repeated labels contribute repeatedly. Tests are supported on the identity component.

## From words to ordinary characters

`WordComparisons.expansion` uses the supported ordered and intertwining comparisons, preservation of dimension by conjugate duality, a whole presentation model and the action laws at $p$. Choose a word representing the identity. Its intertwining trace agrees with the whole unit trace by `kernel_value`. The action at the unit is the identity, so the twisted distributions become ordinary characters. The whole model gives the Arthur trace, and multiplying by the nonzero component index cancels the normalization on the induced side. This is a consequence of the trace comparisons and normalizations in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10, pp. 29–32.

## From ordinary characters to lists

At positive target degree, the identity component has index one or two. `UnitExpansion.finite_and_unitary` applies `LocalGroup.IdentityExpansion.length` to the family indexed by occurrences. That result adds the sign twist of each summand so that the character equality becomes available on the full group. Surjectivity from residual occurrences onto their support gives finite length for every inducing class. If the inductions are unitarizable, `IdentityExpansion.unitary` also gives unitarity of every target label.

`WordComparisons.lists` uses the Noetherian consequence of finite length and a semisimplicity hypothesis to obtain finite constituent lists with splittings. It extends the lists by the empty list off the residual support and lifts the finite index types to the packet universe. `lists_of_unitary` obtains semisimplicity from admissibility and invariant positive forms on the inductions. The trace comparisons and the required forms remain inputs to this deduction.
