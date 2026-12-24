# Changing local normalizations in adelic transfer

Arthur, *The Endoscopic Classification of Representations*, §3.2,
(3.2.1) and p. 137, uses local normalizations whose product is the
canonical global factor. `HeckeNormalizationStatement` gives the
consequence for `Endoscopy.Global.MatchingFamily` and the transfer of
stable semi-finite traces in `Spectral.AdelicTransferTrace`.

Let $e_v\in\mathbb C^\times$ be one almost everywhere and suppose
$\prod_v e_v=1$. An example is the multiplier `Data.epsilon` in
`HeckeWhittakerStatement` under its Artin product hypothesis.
`Contains e V` means that $V$ includes all finite places with $e_v\ne1$.
There is such a finite $V$. The scalar for the joint infinite block is
the product over all infinite places, and the scalar for a finite
block $v$ is $e_v$.

`rows` multiplies the finitely supported coefficient vector of each
matching row by the scalar of its block. At a level containing the
support the block scalars have product one. Multilinearity therefore
preserves the matching equations on the whole tensor product.
`SameAt` records this equivalence for all pairs of tests. The assertion
also gives the equivalence of matches on the restricted tensor space,
since every larger stage still contains the support.

Local transfer existence is preserved by scaling the witness. The set
of regular indices determining the stable quotient is unchanged, and
the omitted unit matches are unchanged because the corresponding
scalars are one. This gives the equivalence of the two `Inputs`
conditions.

For `M : TransferTests D K S H`, assume that `M.bad` contains the finite
support of the change. The last assertion supplies `Valid e M` and
uses `change` to carry the comparison with adelic tests over to the
rescaled rows. `IsMatch` is equivalent at each level with the very same
source and target tests. In particular the `transfer` functions,
defined by choosing a matching level and test and evaluating the
ordered spectral sum, agree for every coefficient family. The statement
concerns a change of scalars with all orbital measures, test maps and
spectral data fixed.
