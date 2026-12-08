# The rank of the long intertwiner on a tame exceptional principal series

This file combines the upper bound of
`Langlands.Covering.KazhdanPatterson.KPWhittakerTameUpperBound` and the lower bound of
`Langlands.Covering.KazhdanPatterson.KPWhittakerTameLowerBound`. Together they give Theorem I.3.5 of
Kazhdan and Patterson (*Metaplectic forms*, Section I.3, printed pp. 79–80) on a tame realization,
in the form of the dimension of the range of the transpose of the long standard intertwiner on
torus functionals. By `rank_kpWhittakerFunctionals_intertwinerImage`, that dimension is the
dimension of the space of Whittaker functionals on the image of the intertwiner.

Notation: \(\varpi_0\) is the uniformizer as a unit, \(N\) is
`kpFreeDotOrbitImageCount (r + 1) n c`, and the longest permutation is `Fin.revPerm`.

## The root condition at an exceptional character

`kpTameRootCondition_of_exceptional`: an exceptional central character satisfies
`KPTameRootCondition` for every permutation. Its root power character at \((a,b)\) is
\(|\cdot|^{\,b-a}\) (`kpRootPowerCharacter_exceptional`). This is trivial on the integral units, and
for \(a<b\) its absolute value at \(\varpi\) is \(q^{-(b-a)}<1\).

## Factorization through a simple step

`range_kpWhittakerTranspose_le_simple`: let \(s_i\) be a descent of \(w\) (\(w(i+1)<w(i)\)), let the
root condition hold for \(w\), and let \(I\) and \(I_2\) be the standard intertwiners (coordinate
measures) for lifts of \(w\) and of \(s_i\) at \(P\). Then the range of \(I^\sharp\) lies in the range
of \(I_2^\sharp\). Write \(w=(ws_i)s_i\). The standard intertwiner for \(ws_i\) at the Weyl twist exists
(`exists_hasKPIntertwiningIntegral_coordinate`, with `KPTameRootCondition.weylTwist`). The composite
with \(I_2\) has the integral property for \(w\) (`hasKPIntertwiningIntegral_comp_succ`), so it is
\(I\) (`HasKPIntertwiningIntegral.unique`). By `kpWhittakerTranspose_comp`, \(I^\sharp\) is
\(I_2^\sharp\) composed with another map.

## The rank

`finrank_range_kpWhittakerTranspose_revPerm`: let \(r\ge1\), and assume:

- the inducing datum \(P\) is tame and unit-symmetric (`IsTameUnitSymmetric`), and \(\sigma\) has a
  normalized integral splitting;
- the central character is exceptional;
- \(H\) is the Hilbert symbol of order \(n\) or its inverse, and \(|n|=1\);
- the additive character has conductor \(\mathcal O\).

Let \(I\) be the standard intertwiner for a lift of the longest permutation, with the coordinate
measure. Then the range of \(I^\sharp\) has dimension \(N\).

- Upper bound: for each simple transposition \(s_i\), the longest permutation has the descent
  \(s_i\). By the factorization, the range of \(I^\sharp\) lies in the range of the transpose of the
  simple intertwiner for \(s_i\). That range has `KPTameSimpleRangeProperty`
  (`kpWhittakerTranspose_simple_range_kpTameSimpleRangeProperty`), and the property passes to the
  smaller space (`KPTameSimpleRangeProperty.mono`). Then `finrank_le_kpFreeDotOrbitImageCount`
  applies.
- Lower bound: for every class \(m\) with trivial stabilizer, the range contains a functional
  supported at \(m\) along the longest permutation (`exists_kpTameSupportedAt_range`). Then
  `kpFreeDotOrbitImageCount_le_finrank` applies.
