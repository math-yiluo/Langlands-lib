# Transferring truncated pairings to left finite tests

`kpTruncatedGramFinite` uses the compact inverse image $L$ of the maximal compact subgroup at infinity. Give $L$ Haar probability. Its elements embed in the norm-one subgroup because they belong to a compact subgroup of the adelic group. They act on the norm-one rational quotient by right translations, continuously in both variables. Right invariance gives measure preservation, and the finite volume theorem for connected reductive groups gives finiteness of the quotient measure.

Apply `kpCompactGramInterpolation` to the two families of square-integrable truncated functions on this quotient. It gives two continuous weights with finite-dimensional left translate spans that reproduce all the mixed integrals simultaneously.

For each weight and its original test, `kpTruncationCompactAverage` produces a left finite adelic test. The truncated convolution for this test at a representative is the weighted average of the original truncated convolution at the right translates of that representative. Right convolution and then truncation preserve left rational invariance. Thus `normOneRationalRestriction_mk` identifies each of those values with the quotient function at the corresponding translated class. Substituting these identities for the two factors gives the required equalities.
