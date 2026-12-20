# The standard comparison with a Laurent series field

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §§7.3 and 8.1–8.7, compares the assertions of
weighted endoscopy across fields with the same residual data.
`StandardChangeStatement` formulates the standard comparison for the
weighted Lie identity of Halleck-Dubé, Theorem 16.6, p. 152.

Fix a root induction, an induced diagram, a Euclidean frame and local data
`X` over a nonarchimedean local field \(F\). Assume normalization of the
ordinary family and every induced family, residue characteristic strictly
above `standardBound` for the absolute rank and finite splitting quotient,
the Levi directions and a chamber for the endoscopic Levi.
Write \(k\) for the residue field of \(F\). The assertion supplies normalized
local data `Y` over \(k((t))\) with the quotient from `ComparisonFields.laurent`,
the same diagram and the same frame. For these data the equation holds for
every regular parameter over \(F\) if and only if it holds for every
integral regular parameter over \(k((t))\).

Here `LocalData.Equation` includes the character on ordinary classes, the
indices and the recursive stable subtraction. The equivalence concerns two
universally quantified assertions. It requires no bijection between all
elements of the two Lie algebras.

`StandardChangeStatement.of_positive` proves the application assuming
this comparison and an invariant frame. Take the normalized `Y` supplied by
the comparison. The characteristic of \(k((t))\) is the prime \(p\) of
\(k\). `standardBound_spec` supplies the good-prime test and coprimality
with the splitting quotient, and `WaldspurgerGood.weyl_order` gives
coprimality with the Weyl group order. The assumed `StandardLocalIdentity`
therefore applies to `Y` at \(p\). The reverse implication of the comparison
gives the equation on every regular parameter over \(F\).
