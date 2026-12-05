# Irreducible quotients of relative Jacquet modules of metaplectic tensor products

Let \(F\) be a nonarchimedean local field, \(n\) an integer that is nonzero in \(F\), and
\(G_s\) the cover `(K s).pointwiseMul (determinantTwist H c)` of \(\mathrm{GL}_s(F)\) for a family
of central cocycles \(K_s\) with values in the \(n\)-th roots of unity. Let \(B\) be a block shape
of \(r\) of positive length, \(S\) a refinement of \(B\) (a block shape \(S_i\) of every block
size \(B_i\)), and \(C\) the flattening of \(S\). Let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be a metaplectic tensor product on the
covered standard Levi of \(B\) (`IsGenuineMetaplecticTensorProduct`). Write \(Y_i\) for the
normalized Jacquet module of \(\pi_i\) along \(S_i\).

The main theorem `exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient`
assumes that every \(Y_i\) has finite length and that irreducible smooth representations of the
covered Levis of the \(S_i\) are admissible. Let \(X\) be an irreducible admissible genuine
representation of the covered Levi of \(C\) that receives a nonzero map \(\varphi\) from the
normalized relative Jacquet module of \(\tau\) along \(C\) (`refinedCoveredFineJacquetFunctor`).
The theorem gives a family \(\alpha\) of irreducible genuine representations indexed by the
blocks of \(C\), a central character \(\omega_0\), and for every block \(i\) of \(B\) a
representation \(Z_i\) with a central character \(\omega_i\), such that

- \(X\) is the metaplectic tensor product of \(\alpha\) with central character \(\omega_0\);
- \(Z_i\) is a subquotient of \(Y_i\);
- \(Z_i\) is the metaplectic tensor product, on the covered Levi of \(S_i\), of the members of
  \(\alpha\) in the subblocks of \(i\) (`nestedRankRep`), with central character \(\omega_i\).

The comparison map data are taken with trivial cochains (hypotheses `hm`, `hmᵢ`, `hm₀`). This is
the "Jacquet module of a metaplectic tensor product" half of Kaplan, Lapid and Zou's
compatibility of the metaplectic tensor product with Jacquet modules (*Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), Proposition 5.1), in the form needed
for irreducible quotients. Their proof is not followed. The Lean proof filters the external
tensor product of the \(Y_i\) by the products of composition series of the factors. It then
uses the power tensor maps of `Langlands.Covering.KazhdanPatterson.CoveredRelativeJacquetImage`
to read \(\varphi\) on one irreducible graded piece.

## Descending maps to graded pieces of a filtration

The namespace `ObjectRepFiltration` gets these results about a linear map \(\Phi\) on a
representation \(A\) with a finite filtration by subrepresentations.

- `exists_step_vanishing`: a nonzero \(\Phi\) vanishes on some step \(A_{j}\) of the filtration and
  not on the next step \(A_{j+1}\). Take the least step on which \(\Phi\) is nonzero. It is not the
  zero step, and the step before it is the one wanted.
- `gradedLift_ker_le`, `gradedLift`, `gradedLift_apply`: if \(\Phi\) vanishes on \(A_j\), then
  \(\Phi\) restricted to \(A_{j+1}\) factors through the graded piece \(A_{j+1}/A_j\). The descended
  map is the lift through the quotient by the kernel of the graded projection.
- `gradedLift_intertwines`: the descended map intertwines whenever \(\Phi\) does, for an action
  of any monoid mapping to the group of \(A\).
- `gradedLift_translate`: suppose \(\Phi'(v) = T(\Phi(g v))\) for a group element \(g\) and a
  linear map \(T\). Then the descents satisfy the same identity on the graded piece.
- `exists_gradedLift_apply_ne_zero`: let the graded piece be irreducible, \(\Phi\) nonzero on
  \(A_{j+1}\), and \(y\) a nonzero vector of the graded piece. Then the descended map is nonzero
  on some translate \(g y\). Otherwise it would vanish on the span of the orbit of \(y\), which
  is everything (`FiniteIndexRestriction.span_orbit_eq_top`).

## Power tensor maps from maps on the product of the inner Levis

In the section `PowerTensorMap`, the representations \(\rho_i\) of the covered Levis of the
\(S_i\) are arbitrary. So is the representation \(\rho\) of the covered Levi of \(C\), regarded as
a subgroup of the covered Levi of \(B\). Suppose given

- intertwiners \(g_i\) from the inner power tensors of the families \(\alpha\) restricted to the
  blocks of \(i\) (`coveredLeviBlockPowerTensor` for \(S_i\)) to \(\rho_i\) restricted to the
  covered power subgroup of \(S_i\);
- a map \(\Psi\) from the external tensor product of the \(\rho_i\) to \(\rho\). It intertwines
  the power subgroup of the product of the inner Levis (`blockCoverPowerSubgroup`), mapped to the
  covered fine Levi by `refinedPowerToFineLevi`.

`relativeJacquetPowerTensorLinearMap` is the composite of the comparison
`refinedBlockPowerTensorEquiv` of the flat power tensor of \(\alpha\) with the external tensor
product of the inner power tensors, the external tensor of the \(g_i\), and \(\Psi\).
`relativeJacquetPowerTensorLinearMap_action` shows that on the image of a flat power tuple
(`flattenedPowerLeviProjection`) this map intertwines the flat power tensor with \(\rho\). It
uses `refinedBlockPowerTensorEquiv_apply_action` and the identity
`refinedPowerToFineLevi_flattenedPowerToRefinedPower`, which holds because the cochains are
trivial. Every element of the covered power subgroup of \(C\) is such an image
(`flattenedPowerLeviProjection_surjective`), which gives `relativeJacquetPowerTensorLinearMap_map`. The
resulting intertwiner is `relativeJacquetPowerTensorMap`, with the formula `relativeJacquetPowerTensorMap_apply`.

## The Jacquet quotient read on the inner Jacquet modules

In the section `JacquetQuotient`, \(q\) is an intertwiner from the normalized relative Jacquet
action of \(\tau\) on the radical coinvariants (`Jacquet.characterTwistedAction` with the
relative normalizing character `refinedCoveredJacquetCharacter`) to a representation \(\xi\) of
the covered fine Levi.

- `refinedCoveredJacquetCharacter_fineBlockCoverLift`: at the lift `fineBlockCoverLift` of a
  tuple of inner Levi elements, the relative normalizing character is the product of the inner
  normalizing characters. This is `refinedCoveredInverseHalfCharacter_blockCoverLift`.
- `blockJacquetTensorMap`: for a power tensor map \(f\) of \(\tau\), the composite of
  the coinvariant equivalences of the inner normalized Jacquet modules
  (`kpNormalizedJacquetCoinvariantEquiv`, assembled by `FiniteTensorFiltration.externalCongr`),
  the inverse of the product Jacquet comparison `FiniteTensor.productJacquetActionEquiv`, the
  relative coinvariant map `blockTensorRelativeCoinvariantMap` of \(f\), and \(q\). It is a
  linear map \(\Phi_f\) from the external tensor product of the \(Y_i\).
- `blockJacquetTensorMap_isIntertwining`: \(\Phi_f\) intertwines the power subgroup of the
  product of the inner Levis, by `blockTensorRelativeCoinvariantMap_isIntertwining`.
- `blockJacquetTensorMap_translate`: for the translate of \(f\) by an inner Levi tuple \(w\)
  (`blockTensorPowerTranslate`),
  \(\Phi_{f^w}(v) = \xi(\mathrm{lift}(w))\,\Phi_f(w^{-1} v)\). This follows from
  `blockTensorRelativeCoinvariantMap_translate`.
- `blockJacquetTensorMap_ne_zero`: if \(\tau\) is irreducible, \(f\) is nonzero and \(q\) is
  nonzero, then \(\Phi_f\) is nonzero. The translates of the image of the relative coinvariant
  map span the relative Jacquet module (`span_blockTensorRelativeCoinvariantMap`), so \(q\)
  cannot vanish on that image (`Clifford.comp_ne_zero_of_spanning_image`).
- `blockJacquetTensorMap_translate_eq_zero`: if \(\Phi_f\) vanishes on a subrepresentation of the
  external tensor product, so does \(\Phi_{f^w}\), by the translate formula.

## Proof of the main theorem

1. *The quotient map.* Through `refinedCoveredJacquetCoinvariantEquiv` and the identification of
   the covered Levi of \(C\) with a subgroup of the covered Levi of \(B\)
   (`Aubert.General.subgroupOfContinuousEquiv`), \(\varphi\) becomes a nonzero intertwiner \(q\)
   as above, with \(\xi\) the representation of \(X\). Let \(f_0\) be the nonzero power tensor
   map that witnesses \(\tau = (\otimes \pi_i)_\omega\). Then \(\Phi_{f_0} \ne 0\).
2. *The filtration.* Choose composition series of the \(Y_i\)
   (`Parabolic.exists_hasSimpleFactors_of_hasFiniteLength`).
   `FiniteTensorFiltration.exists_external` gives a filtration of
   \(\bigotimes_i Y_i\) whose graded pieces are equivalent to external tensor products of graded
   pieces of the factors. By `exists_step_vanishing` there is a step \(j\) with
   \(\Phi_{f_0}\) zero on \(A_j\) and nonzero on \(A_{j+1}\). By
   `blockJacquetTensorMap_translate_eq_zero` every translate \(\Phi_{f_0^w}\) vanishes on
   \(A_j\) too.
3. *The inner representations.* The graded piece \(A_{j+1}/A_j\) is equivalent to
   \(\bigotimes_i P_i\), with \(P_i\) an irreducible graded piece of the composition series of
   \(Y_i\). It is smooth (`ObjectRepFiltration.isSmooth_gradedRepresentation`), a subquotient of
   \(Y_i\) (`WeylBranchPieces.isSubquotient_gradedRepresentation`), and genuine
   (`GenuineSmoothRep.property_of_subquotient`). So it is a genuine representation \(Z_i\),
   admissible by hypothesis. The decomposition theorem
   `exists_isGenuineMetaplecticTensorProduct_of_isAdmissible` writes \(Z_i\) as a metaplectic
   tensor product of an irreducible family \(\beta_i\) with central character \(\omega_i\).
   The flattened family \(\alpha\) is \(\beta\) read through `BlockShape.flattenBlockEquiv`, and
   its nested reading is \(\beta\) again: casting along an equality of ranks is
   heterogeneously the identity.
4. *A nonzero vector.* Let \(f_i\) be the nonzero power tensor maps that witness the \(Z_i\),
   with vectors \(v_i\) such that \(f_i(v_i) \ne 0\). The pure tensor \(y\) of the
   \(f_i(v_i)\) is nonzero (`TensorDecomposition.tprod_ne_zero`). The external tensor product of
   the irreducible admissible \(P_i\) is irreducible (`FiniteTensor.isIrreducible_external`, with
   Schur's lemma `admissibleSchur_scalarEndomorphism`). So
   `exists_gradedLift_apply_ne_zero` gives a tuple \(g\) with the descent of \(\Phi_{f_0}\)
   nonzero at \(g y\). Let \(w\) be the inner Levi tuple with \(w^{-1} = g\). By
   `gradedLift_translate` and the translate formula, the descent of \(\Phi_{f_0^w}\) is nonzero
   at \(y\).
5. *The witness for \(X\).* The descent of \(\Phi_{f_0^w}\), composed with the equivalence of
   the graded piece with \(\bigotimes_i P_i\), is a map \(\Psi\). It intertwines the power
   subgroup of the product of the inner Levis, by `gradedLift_intertwines` and
   `blockJacquetTensorMap_isIntertwining`. The intertwiner `relativeJacquetPowerTensorMap` built from
   \(\Psi\) and the \(f_i\) sends the preimage of the pure tensor of the \(v_i\) under
   `refinedBlockPowerTensorEquiv` to \(\Psi(y) \ne 0\). So it is a nonzero power tensor map of
   \(\alpha\) into \(X\). The central character \(\omega_0\) of \(X\) comes from
   `exists_isGenuineMetaplecticTensorProduct_of_isAdmissible` applied to \(X\).

The elaboration of `blockJacquetTensorMap_ne_zero`, of the power tensor map lemmas and of the
main theorem needs raised but finite heartbeat limits.
