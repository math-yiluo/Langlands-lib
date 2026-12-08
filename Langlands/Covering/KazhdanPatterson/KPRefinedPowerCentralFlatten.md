# Central power tuples from a flattened metaplectic tensor product

This module proves `refinedPowerCentralCompatible_of_flatten`. It supplies the hypothesis
`RefinedPowerCentralCompatible` of `exists_refinedInduction_piEquiv_blockInduction` (module
`KPRefinedInductionPowerEquiv`) from the metaplectic tensor products themselves, without any
assumption on representations of the coarse blocks. It is a lemma for
`KPProductConstituentFactorsStatement`, the constituent factorization of regrouped products of
genuine representations. That statement is a consequence of Proposition 5.2(1) (multiexactness
and multiadditivity of the product with fixed central character) together with the regrouping
isomorphisms (5.3) of Proposition 5.2(4) in Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field* (Represent. Theory 27, 2023). The compatibility of central
characters established here is implicit there; the formulation through power tuples is internal
to the Library.

## Setting

Let \(F\) be a non-archimedean local field, \(n\ne0\) in \(F\), \(H\) a pairing
\(F^\times\times F^\times\to\mu_n(F)\) and \(G_s\) the cover of \(\mathrm{GL}_s(F)\) given by the
cocycle `K s` multiplied by `determinantTwist H c`, with local splitting data `D s`. Fix a
faithful character \(\varepsilon\) of \(\mu_n(F)\). Let \(B\) be a nonempty block shape of
\(r\), \(S\) a refinement of every block \(B_i\) into a nonempty shape \(S_i\), and
\(C\) = `B.flatten S`. Fix comparison data `m`, `mᵢ`, `m₀` for the block Levi cocycles of
\(B\), the \(S_i\) and \(C\), all with comparison cochain identically \(1\). Let

- \(\alpha_k\) be irreducible genuine representations of the covers of the blocks of \(C\);
- \(\tau_{S,i}\) be a metaplectic tensor product of the \(\alpha\) in the block \(i\)
  (`nestedRankRep B S K H c ε D α i`) on the covered Levi of \(S_i\), with central character
  \(\omega_{S,i}\);
- \(\tau_B\) be a metaplectic tensor product of all of \(\alpha\) on the covered Levi of \(C\),
  with central character \(\omega\) of the centre of \(G_r\).

Assume the torus law \(G_s(\mathrm{diag}(t),\mathrm{diag}(u))=\) `torusPairing H c t u` for every
\(s\), that \(H\) is skew-symmetric and that its radical is the \(n\)-th powers, and \(0<r\).

`RefinedPowerCentralCompatible B S K H c m hB ε D τS ω` says: every power tuple \(q\) (an element
of the blockwise determinant-power subgroup lying in the product of the covered Levis of the
\(S_i\)) whose image \(z\) = `fineLeviPowerMap q` in the covered Levi of \(C\) belongs to the
centre of the ambient cover \(G_r\) (that is, to `coveredLeviAmbientCenter C σ`) acts on the
external tensor product of the \(\tau_{S,i}\) by the scalar \(\omega(z)\) (read through
`coveredLeviCenterCharacter`). Centrality of \(z\) in the covered Levi of \(C\) alone would be a
weaker condition: for \(F=\mathbb{Q}_3\), \(n=1\), \(B=(1,1)\) and the trivial refinement, the
power tuple \((3,1)\) has image \(\mathrm{diag}(3,1)\), which is central in the diagonal Levi of
\(\mathrm{GL}_2\) but not a scalar matrix, so \(\omega\) has no value there.

## The theorem

`refinedPowerCentralCompatible_of_flatten` concludes `RefinedPowerCentralCompatible` under the
hypotheses of the setting.

*Proof.* Let \(q\) be a power tuple whose image \(z\) in the covered Levi of \(C\) belongs to
the centre of the ambient cover \(G_r\).

1. \(z\) is central in the ambient cover by hypothesis and a determinant power in the coarse
   blocks (`mem_coveredLeviPowerSubgroup_iff`, `mem_blockCoverPowerSubgroup_iff`). A central element
   of the ambient cover that is a determinant power in the coarse blocks is one in the fine
   blocks (`center_inf_powerLeviPreimage` for both shapes, using the torus law and the
   hypotheses on \(H\)).
2. So \(z\) is the projection of a tuple \(y\) of fine determinant-power elements
   (`flattenedPowerLeviProjection_surjective`). The nested assembly \(x'\) of \(y\)
   (`flattenedPowerToRefinedPower`) is a power tuple with the same image as \(q\)
   (`refinedPowerToFineLevi_flattenedPowerToRefinedPower`), so it acts on the external tensor
   product of the \(\tau_{S,i}\) as \(q\) does (`fineLeviPowerMap_ker_le`).
3. The coordinates of \(x'\) lift to central elements of the block covers
   (`mem_center_of_blockCoverLift_mem_center`), so they act on the \(\tau_{S,i}\) through the
   \(\omega_{S,i}\).
4. Every coordinate \(y_k\) is central in its block cover
   (`coveredLeviPowerEquiv_projection`, `mem_center_of_blockCoverLift_mem_center` for \(C\)),
   so it acts on the irreducible \(\alpha_k\) by a scalar \(s_k\)
   (`exists_centralCharacter_of_irreducible_localCover`). Hence \(z\) acts on the power tensor
   of the \(\alpha_k\) on the covered Levi of \(C\) by \(s=\prod_k s_k\)
   (`coveredLeviBlockPowerTensor_apply`, `external_apply_eq_prod_smul`).
5. The nonzero power-tensor map of \(\tau_B\) intertwines this action with the action of \(z\)
   on \(\tau_B\), which is \(\omega(z)\); evaluating at a vector with nonzero image gives
   \(s=\omega(z)\).
6. The power tensors of the blocks of \(C\) and the nested power tensors of the \(S_i\) are
   compared by `refinedBlockPowerTensorEquiv_apply_action`. With the nonzero power-tensor maps of
   the \(\tau_{S,i}\), evaluated on the pure tensor of vectors with nonzero images (which is
   nonzero by the private auxiliary lemma `tprod_ne_zero_of_forall_ne_zero'`: apply the
   product of linear functionals equal to \(1\) on the factors), this gives that \(s\) is the
   product of the \(\omega_{S,i}\) of the coordinates of \(x'\).
7. Combining 2, 3, 5 and 6, \(q\) acts by \(\omega(z)\) on the external tensor product of the
   \(\tau_{S,i}\).
