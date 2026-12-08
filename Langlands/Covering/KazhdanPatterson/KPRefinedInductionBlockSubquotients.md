# Block factors of a metaplectic tensor product inside a relative induction

This module supplies lemmas for `KPProductConstituentFactorsStatement`, the constituent
factorization of regrouped products of genuine representations of the Kazhdan–Patterson type
covers. That statement is a consequence of Proposition 5.2(1) (multiexactness and
multiadditivity of the product with fixed central character) together with the regrouping
isomorphisms (5.3) of Proposition 5.2(4) in Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field* (Represent. Theory 27, 2023). If a metaplectic tensor product on a coarse covered Levi is a
subquotient of a relative induction from a finer covered Levi, its block factors can be replaced
by irreducible subquotients of the normalized block inductions. The argument compares the two
sides on determinant-power subgroups, as Mezo does for metaplectic tensor products (Pacific J.
Math. 215 (2004)); this route is internal to the Library.

## Weak equivalence from a common summand

`exists_isKPWeaklyEquivalent_of_isSubquotient_powerRestriction`. Let \(\sigma\) be a cover of
\(\mathrm{GL}_s(F)\), \(s>0\), by \(\mu_n(F)\) with local splitting data \(D\), \(n\ne0\) in
\(F\), \(\varepsilon\) a faithful character of \(\mu_n(F)\), and \(N\) the preimage of the
determinant-power subgroup `determinantPowerSubgroup n s F` under the projection. Let \(\pi\) and
\(A\) be genuine representations of \(\sigma\), with \(\pi\) irreducible and \(A\) of finite
length. Let \(U\) be an atom of the lattice of subrepresentations of the restriction
\(\pi|_N\), and assume \(U\) is an actual subquotient of \(A|_N\). Then there is an irreducible
genuine actual subquotient \(E\) of \(A\) such that \(\pi\) and \(E\) are weakly equivalent
(`IsKPWeaklyEquivalent`).

*Proof.* \(N\) is normal of finite index (`determinantPowerSubgroup_finiteIndex`). Restriction
to \(N\) preserves short exact sequences
(`SmoothRep.restrictSubgroupFunctor_mapsShortExactIntertwiners`), and \(U\) is irreducible
(`FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom`). Since \(A\) has finite
length, `ObjectRepFiltration.exists_irreducible_subquotient_of_image` gives an irreducible
actual subquotient \(E\) of \(A\) such that \(U\) is an actual subquotient of \(E|_N\); \(E\)
is genuine (`GenuineSmoothRep.property_of_subquotient`). The restriction \(E|_N\) is semisimple
(`FiniteIndexRestriction.isSemisimpleRepresentation_comp`), so some intertwiner
\(E|_N\to U\) is surjective (`WeylBranchPieces.exists_surjective_of_isSemisimple`). Composed
with the inclusion \(U\subseteq\pi|_N\) it is a nonzero intertwiner \(E|_N\to\pi|_N\), and
`isKPWeaklyEquivalent_of_powerRestrictionIntertwining` gives the weak equivalence.

## Replacing the block factors

`exists_blockSubquotients_of_isSubquotient_refinedInduction` works in the setting of
`exists_refinedInduction_piEquiv_blockInduction` (module `KPRefinedInductionPowerEquiv`): the
covers \(G_s\) (cocycles `K s` multiplied by `determinantTwist H c`) satisfy the torus law with
\(H\) skew-symmetric with radical the \(n\)-th powers, \(0<r\); \(B\) is a nonempty block shape
of \(r\) with a refinement \(S\) into nonempty shapes and \(C\) = `B.flatten S`; the comparison
data `m`, `mᵢ`, `m₀` have trivial cochains; \(\tau_{S,i}\) is a metaplectic tensor product of the
irreducible family \(\alpha\) restricted to the block \(i\), with central character
\(\omega_{S,i}\); \(\tau_B\) is one of all of \(\alpha\) on the covered Levi of \(C\), with
central character \(\omega\); and `RefinedPowerCentralCompatible B S K H c m hB ε D τS ω` holds.
Write \(R\) for the relative normalized induction of \(\tau_B\) to the covered Levi of \(B\) and
\(I_{S,i}\) for the normalized induction of \(\tau_{S,i}\) to \(G_{B_i}\).

Let \(Y\) be a metaplectic tensor product, for `m` and \(\omega\), of irreducible genuine
representations \(X_i\) of the \(G_{B_i}\), and assume \(Y\) is an actual subquotient of
\(R\). Then there are irreducible genuine actual subquotients \(X'_i\) of the \(I_{S,i}\) such
that \(Y\) is a metaplectic tensor product of the \(X'_i\), for `m` and \(\omega\).

*Proof.* Write \(N_i\) for the determinant-power preimages `powerFactorPreimage B n κ H c i`,
\(N\) for the determinant-power subgroup of the covered Levi of \(B\), and \(q:\prod_i N_i\to N\)
for `coarsePowerQuotient`.

1. By `exists_refinedInduction_piEquiv_blockInduction`, for some \(k>0\) the product of \(k\)
   copies of \((R|_N)\circ q\) is equivalent to a product of copies of the external tensor
   product \(\boxtimes_i I_{S,i}|_{N_i}\).
2. The nonzero power-tensor map of \(Y\), read through `blockPowerTensorPullback`, is a nonzero
   intertwiner \(w:\boxtimes_i X_i|_{N_i}\to (Y|_N)\circ q\).
3. Each \(X_i|_{N_i}\) is the sum of finitely many atoms (`FiniteIndexRestriction.exists_finite_atoms`),
   so for one atom \(\rho_i\) in every factor \(w\) is nonzero on \(\boxtimes_i\rho_i\)
   (`FiniteTensor.exists_comp_externalMap_ne_zero`). The \(\rho_i\) are irreducible of countable
   dimension (`localSplit_rank_le_aleph0`), so Schur's lemma (`countableDimensionalSchur`) makes
   \(\boxtimes_i\rho_i\) irreducible (`FiniteTensor.isIrreducible_external`). Hence the
   restriction of \(w\) is injective, and \(\boxtimes_i\rho_i\) is an actual subquotient of
   \((Y|_N)\circ q\) (`Langlands.Classification.A6ii.isSubquotient_of_injective`).
4. Restricting the subquotient relation \(Y\preceq R\) along \(N\) and \(q\)
   (`WeylBranchPieces.IsSubquotient.comp`), and using that \((R|_N)\circ q\) is a quotient of
   the product of \(k\) copies of itself (`Clifford.piProj`), the equivalence of step 1 shows
   that \(\boxtimes_i\rho_i\) is an actual subquotient of a product of copies of
   \(\boxtimes_i I_{S,i}|_{N_i}\), hence of \(\boxtimes_i I_{S,i}|_{N_i}\) itself
   (`WeylBranchPieces.IsSubquotient.of_piRepresentation`). Since the \(\rho_i\) are
   irreducible, every \(\rho_i\) is an actual subquotient of \(I_{S,i}|_{N_i}\)
   (`FiniteTensor.isSubquotient_factor_of_external`).
5. \(I_{S,i}\) has finite length (`kpNormalizedInduction_obj_hasFiniteLength`, as \(\tau_{S,i}\)
   is irreducible), so the first result gives an irreducible genuine actual subquotient
   \(X'_i\) of \(I_{S,i}\) weakly equivalent to \(X_i\).
6. A metaplectic tensor product of the \(X_i\) is one of weakly equivalent factors
   (`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences`).
