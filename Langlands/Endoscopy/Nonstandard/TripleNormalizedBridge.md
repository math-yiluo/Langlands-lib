# From normalized transfer for compatible kernels to stable sum transfer

Module `Langlands.Endoscopy.Nonstandard.TripleNormalizedBridge` states that the
stable sum transfer `TripleSumTransferStatement` (module
`Langlands.Endoscopy.Nonstandard.TripleSumTransfer`) follows from normalized
transfer for compatible Fourier kernels.

## Two normalizations of the same orbital integrals

For a nonstandard triple `T : Triple A B` over a characteristic-zero
nonarchimedean local field `F`, the Library has two formulations of the transfer
of Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales orbitales*
(manuscript, 2006), §1.7, p. 15.

- `TripleSumTransferStatement` uses the plain stable sums `StableFamily.sum`.
  Each rational orbit of a regular stable class carries its own quotient
  measure, and the centralizer measures of the two sides are tied by
  `LeviTriple.MatchedMeasures`: for each pair of representatives some
  identification of centralizers with `LeviTriple.IdentifiesCentralizers`
  carries one centralizer Lie measure to the other. This is the normalization of
  §3.10, p. 39.
- `LieTrace.NormalizedTransfer T.toLeviTriple P Q` (module
  `Langlands.Endoscopy.LieTrace.Transfer`) uses kernels `P :
  LieKernel.Kernel A.group ψ` and `Q : LieKernel.Kernel B.group ψ`. These fix a
  quotient measure at every regular point. The normalized orbital integral
  `Kernel.J` multiplies the orbital integral by the factor
  `lieDiscriminantFactor`, the square root of the normalized absolute value of
  the Lie discriminant. `LieKernel.NonstandardCompatible T.toLeviTriple P Q`
  (module `Langlands.Endoscopy.LieKernel.Analysis`) says that both are kernels
  and that at all corresponding regular points the centralizer measures of `P`
  and `Q` correspond through an identification of centralizers, in the
  exponential chart (`LieKernel.CompatibleAt`).

The two formulations differ only by normalizing constants. On one regular
orbit, two choices of Haar measure on the centralizer differ by a positive
scalar, and so do the compatible quotient measures, inversely. The
discriminant factors on the two sides of a correspondence have a constant ratio
(`LieKernel.DiscriminantRatioStatement`, module
`Langlands.Endoscopy.LieKernel.DiscriminantRatio`). The exponential comparison
of a Haar measure on a regular centralizer with one on its Lie algebra is unique
and homogeneous (`LieKernel.CartanExponentialExistsStatement`, module
`Langlands.Endoscopy.LieKernel.CartanExponential`). Together these identify the
scalars for matched measure families with those of compatible kernels. So a
pair of normalized matching tests becomes, after rescaling one test by a
constant that depends only on the triple, a pair of tests with equal stable
sums.

## The statement

`TripleNormalizedBridgeStatement` takes three premises:

1. `LieKernel.DiscriminantRatioStatement`;
2. `LieKernel.CartanExponentialExistsStatement` at universe level `0`;
3. for every nonstandard triple `T : Triple A B` over a field as in
   `TripleSumTransferStatement` and all ambient Haar measures `dg`, `dh`, there
   are a unitary additive character `ψ` and kernels `P`, `Q` whose ambient
   measures are `dg` and `dh`, such that
   `LieKernel.NonstandardCompatible T.toLeviTriple P Q` and
   `LieTrace.NormalizedTransfer T.toLeviTriple P Q` hold.

Its conclusion is `TripleSumTransferStatement`. The third premise asks for one
pair of kernels for each triple and pair of ambient measures, and nothing
about the existence of kernels is assumed separately.

## Declarations

- `TripleNormalizedBridgeStatement`: the implication above. This module states
  it and does not prove it.
