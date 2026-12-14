# Weak coinvariant bounds by comparison of translated parameters

Let `X` be an admissible finitely generated Harish-Chandra module with strict
coinvariant bounds and infinitesimal character `ψ`. Translate it using a
finite-dimensional module with weight basis of weights `η i` on a split Cartan
`K` of the complex Lie algebra. Assume inner type and that the translation has
scalar infinitesimal character corresponding to the parameter `lam` on `K`.

`GKModule.exists_positive_source_weight` starts with a nonzero eigenfunctional
on the ordinary quotient of the translation by the nilradical of a minimal
pair `P`. Let `c` be its eigenvalue for a nonzero closed positive split
element `a`. Fix a split Cartan `H` containing `P.regularComplex`. There are
a complex Lie automorphism taking `H` to `K` and the complexified `a`
to `Z` in `K`, and an index `i` such that

* `lam - η i` has parameter character `ψ`,
* the real part of `(lam - η i) Z` is positive, and
* `c = lam Z + P.rho a`.

Indeed, nilradical finite generation gives finite-dimensional first quotients.
Choose a regular element of `H` whose chamber closure contains the given
parabolic direction. `JacquetTranslation.exists_functional` refines the
eigenvalue to a Borel coinvariant functional on the translation. Subtract
the half-sum of positive roots from its weight to obtain the parameter.
`exists_jacquet_identification` aligns its parameter with `lam` and transports
the entire weight basis of the finite module. Pull the functional back along
`generalizedEigenspaceProjection` and use `IsCoinvariantWeight.exists_sub_weight`
to obtain a Borel coinvariant functional on `X`. The character identity follows
from `MirrorTensor.central_eq`. Applying
`HasStrictCoinvariants.lt_re_of_coinvariantWeight` and cancelling the half-sum
gives the strict inequality.

`GKModule.HasTranslationSignComparison` requires that, under these character
and conjugacy constraints, positivity at `lam - η i` implies nonnegativity
at `lam`. With this hypothesis, `GKModule.hasWeakCoinvariantsAt_translation`
deduces the weak inequality for `P` from the formula for `c`.
