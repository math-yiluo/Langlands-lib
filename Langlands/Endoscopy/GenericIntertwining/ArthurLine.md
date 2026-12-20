# Arthur normalization and decomposition along a line

AGIKMS (arXiv:2410.13504v3), §1.7, defines the normalizing scalar as
$\lambda(w)/\gamma_A(0)$ for the dual adjoint action. `ArthurLine` stores
its root field labels and two functions of the twist $z$ and factor
variable $s$. The supplied $L$ and $\epsilon$ functions are intended for
that same dual action in both evaluations of $L$. `scalar` uses
`LocalFactor.arthurGamma`.

`RankOneFields.factor` reads the field constants from a function `lam`
on labels. An $\mathrm{SL}_2$ root contributes $\lambda(F_a/F)$. A unitary
root contributes $\lambda(E_a/F)^2\lambda(F_a/F)^{-1}$. The list contains
one entry per inverted reduced root, with repeated field labels allowed.
The identification of fields, the rank-one types, the extension constants
and the factor functions for a specific group are external inputs.

`Decomposes` expresses the root partition in §2.3 by a permutation of the
concatenated lists, and the direct sum consequences for the three factor
evaluations by products on a punctured neighborhood. Permutation invariance
proves the Weyl factor product, and multiplying the corresponding fractions
proves `Decomposes.scalar` for any ordered list of steps. `scalar_congr`
expresses the analogous transport under preservation of the field list up
to permutation and of the three evaluations, as used in Lemma 2.1.8.

`Matches` compares a step with the entire reciprocals in `SpectralStep`.
It allows a common nonzero factor in the Weyl and epsilon terms, for example
the common correction in a pair over an extension. This factor cancels.
`Decomposes.normalizer` combines the comparisons on a common punctured
neighborhood. `SpectralStep.normalizer_ne` uses regularity at one and
punctured nonvanishing of the base denominator. `extendsAtZero` uses
`SpectralStep.cancel` and `analytic_ratio` to extend the product of the
coefficient with any such normalizer holomorphically, with the indicated
ratio as value. These are one-variable assertions and do not assume
regularity of the separate factors at zero.
