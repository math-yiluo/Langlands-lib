# Proof of global transfer for a relevant datum

`globalTransfer` proves `GlobalTransferStatement`, the relevant case of the
first proposition of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.4.9, pp. 1202–1203. It combines four theorems of
the Library:

* `globalExpansion`, the proof of `GlobalExpansionStatement` (X.4.9 (3)–(5));
* `leviCoefficient`, the proof of `LeviCoefficientStatement`;
* `unramifiedDescent`, the proof of `UnramifiedDescentStatement` (X.4.1);
* `semiGlobalTransfer`, the proof of `SemiGlobalTransferStatement` (X.4.8).

## Reduction to one Levi

Under `D.Converges B O.tree μ`, `globalExpansion` shows that every integrand
`D.term B O.tree l z f` is integrable for `μ l` and writes the endoscopic
value `D.endoscopic B O.tree μ f` as
$\sum_l \sum_z$ `(D.L l z).weight P.M` $\cdot \int_h$ `D.term B O.tree l z f h`.
Unfolding `GlobalWeights.ordinary` and `value` writes the ordinary value
`O.ordinary μ R f` as $\sum_l \int_h$ `O.weight l h * (R l h).invariant f`, so
the two sums over `l` are compared term by term. For fixed `l` the constants
are moved inside the integrals (`integral_const_mul`) and the finite sum over
the lower translates `z` is moved inside the integral (`integral_finsetSum`,
using the integrability above). It remains to compare the two integrands
almost everywhere (`integral_congr_ae`). Since the lower support is finite,
the hypotheses on `UpperTransfer`, one for each `z`, hold simultaneously for
almost every `h` (`ae_all_iff`).

## The three pointwise identities

**The weight (private lemma `transfer_weight`).** For almost every `h`,
`O.weight l h` is the sum over the support of `l` of $n_{l,z}^{-1}$ times
`B.weight O.tree l z h`, where $n_{l,z}$ is the relative index
`(S.A l).relIndex ((S.D l z).subgroupOf T)` of `sumTranslates`.
`unramifiedDescent`, under `S.Compatible`, is applied with the filter
`ae (μ l)`, the single-block values `(O.blocks i m).value (O.axis h)` on the
ordinary side and the stable leaves `B.leaf h` on the endoscopic side. The
hypothesis `O.Matches B μ` is exactly the required almost-everywhere
single-block identity for every block and every Levi. The first conclusion,
at the tree `O.tree`, identifies the ordinary recursion (which is
`O.weight`) with the transfer of the stable recursion; evaluated at `l`, that
transfer is `sumTranslates`, and the finset sum over the support is rewritten
as a sum over its subtype (`Finset.sum_coe_sort`).

**The lower coefficient (private lemma `lower_weight`).** For each `z`, the
hypothesis `LowerCoordinates P.M (D.L l z) index` supplies the injective
continuous homomorphism and the fixed-centre coordinates required by
`leviCoefficient`, whose last clause computes the coefficient
`(D.L l z).weight P.M` (the rational number `Elliptic.weight` cast to ℂ) as
the reciprocal of the relative index. With the index of the hypothesis this is
$n_{l,z}^{-1}$, the factor of the weight identity.

**The upper sum (private lemma `upper_transfer`).** For each `z` and almost
every `h`, an `UpperTransfer` gives a finite family `Q` of semi-global
comparisons with coefficients `coeff` on a common regular locus. The sum
$\sum_j$ `wt j * row f j` over the upper translates equals
`(R l h).invariant f`. By `semiGlobalTransfer` for the family `Q` with the
unitary central characters, the weak extension to zero of the combination of
the endoscopic characters is equivalent to that of the ordinary characters;
the `ordinary` field gives the latter with limit `(R l h).invariant f`, so the
endoscopic combination tends to `(R l h).invariant f`. On the other hand the
`stable` field gives, for each upper translate, the limit `row f j` of the
combination of the stable transferred terms, and the finite sum of these limits
(`tendsto_finsetSum`) is the limit of $\sum_j$ `wt j * row f j`. Unfolding
`PlaceComparison.endoscopic`, `PlaceCharacter.endoscopic` and
`CentreTranslates.sum`, exchanging the sums over the tensor components and the
translates (`Finset.sum_comm`) and reindexing each family by `reindex m`
with the weights `weights m j` shows that the two functions of the regular
parameter coincide. The hypothesis `0 ∈ closure regular` makes the filter
$\mathcal N_{\mathrm{regular}}(0)$ nontrivial, so the two limits agree
(`tendsto_nhds_unique`). Applied to the reindexed sum over `D.upper l z`,
this is the identity `D.mid l z h f = (R l h).invariant f`, the comparison in
(5) with the induced character.

## Conclusion

For almost every `h`, the integrand on the endoscopic side is
$\sum_z n_{l,z}^{-1}\cdot$ `B.weight O.tree l z h * D.mid l z h f` after
`lower_weight`, and the
integrand on the ordinary side is
`O.weight l h * (R l h).invariant f`; `transfer_weight`, distributed over the
sum (`Finset.sum_mul`), and `upper_transfer` make them equal. This is the
equality of (3) with the ordinary expression (1) of X.4.9.
