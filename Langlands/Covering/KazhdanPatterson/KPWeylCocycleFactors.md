# Normalizing factors of products of Weyl elements and generic parameters

Kazhdan and Patterson normalize the standard intertwiner of \(w\) on
printed p. 67 of *Metaplectic forms* (Publ. Math. IHÉS 59 (1984), PDF
p. 34). They use products, over the positive roots \(\alpha\) inverted by
\(w\), of reciprocal Euler factors \(E(|\cdot|_F\chi_\alpha)\) (the
denominator `kpIntertwiningNormalizingDenominator`) and of the scales
\(|n|_F^{-1/2}q^{f(\chi_\alpha)/2}m^{-1}\) (`kpIntertwiningNormalizationScale`).
Here \(\chi_\alpha\) is the root power character of the central
character (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningFactors`). This
module proves the properties of these products used in the reduction of
Theorem I.2.6 to simple reflections.

## Products over inverted roots

For a length-additive product \(w_1w_2\), the inversion set of \(w_1w_2\)
is that of \(w_2\) together with the image under \(w_2^{-1}\) of that of
\(w_1\) (`prod_permutationInversions_mul_of_length_additive`, module
`Langlands.Group.GL.PermutationInversionComposition`). Root characters of
the Weyl pullback \(X^{g_2}\) are those of \(X\) at the roots transported
by \(w_2^{-1}\) (`kpRootPowerCharacter_weylTwist`, and
`kpUnramifiedRootCharacters_weylTwist_apply` for unramified twists).
Hence:

- `kpIntertwiningRegularizingFactor_mul_of_length_add`: for any root
  characters \(\chi\) and \(\chi'\) with
  \(\chi'_{ij}=\chi_{w_2^{-1}i,\,w_2^{-1}j}\), the regularizing factor of
  \(w_1w_2\) at \(\chi\) is that of \(w_2\) at \(\chi\) times that of
  \(w_1\) at \(\chi'\);
- `kpIntertwiningNormalizingDenominator_mul_of_length_add`: at an
  unramified twist \(X_z\),
  \(d_{w_1w_2}(X_z)=d_{w_2}(X_z)\,d_{w_1}\bigl((X^{g_2})_{z\circ w_2^{-1}}\bigr)\);
- `kpIntertwiningNormalizationScale_mul_of_length_add`:
  \(a_{w_1w_2}(X)=a_{w_2}(X)\,a_{w_1}(X^{g_2})\);
- `kpIntertwiningNormalizingDenominator_one`,
  `kpIntertwiningNormalizationScale_one`: both products are \(1\) for the
  identity permutation (`permutationInversions_one_eq_empty`).

## Denominators at unramified twists

`kpIntertwiningNormalizingDenominator_eq_eval`: the denominator at the
unramified twist \(X_z\) is the evaluation at \(z\) of the Laurent
polynomial `kpRegularizingPolynomial` for the characters
\(|\cdot|_F\chi_{ij}\). This follows from `kpRegularizingPolynomial_eval`
and `kpRootPowerCharacter_unramifiedTwist` (module
`Langlands.Covering.KazhdanPatterson.KPUnramifiedEulerFactors`). So
`isFiniteLaurentFunction_kpIntertwiningNormalizingDenominator` holds.
`exists_kpIntertwiningNormalizingDenominator_ne_zero`: for \(n\neq0\)
there are parameters at which the denominator does not vanish. These are
parameters at which every twisted value \(|\varpi|_F\chi_{ij}(\varpi)z_i^n/z_j^n\),
\((i,j)\) inverted, has absolute value below \(1\), so that each factor
is nonzero (`kpInverseTateFactor_ne_zero_of_norm_lt_one`). Such
parameters exist by the argument of
`kpUnramifiedConvergenceChamber_nonempty`, reproduced here as a private
lemma.

## Generic parameters

`IsFiniteLaurentFunction.isOpen_dense_ne_zero`: a finite Laurent function
that does not vanish identically is nonzero on an open dense set. Its
nonvanishing set is open because Laurent evaluation is continuous on
\((\mathbb C^\times)^r\) (`continuous_finiteLaurentEvaluation`, module
`Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion`). If it
vanished on a nonempty open set, its polynomial would be zero
(`Plancherel.finiteLaurent_eq_zero_of_eval_on_open`).
