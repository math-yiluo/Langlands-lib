# Weak cuspidal supports of the factors of a metaplectic tensor product

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). Fix the
family of covers \(\mathcal G_s\) = `(K s).pointwiseMul (determinantTwist H c)` of
\(\mathrm{GL}_s(F)\), with local split data `D s`, and a faithful character \(\varepsilon\) of the
\(n\)-th roots of unity. Let \(B\) be a block shape of \(r\), \(S\) a refinement of \(B\) (a block
shape `S i` of every block), and \(C\) = `B.flatten S` the flattened block shape of \(r\).

The module states and proves, for the covers of Kazhdan and Patterson, one step of the theory of
cuspidal supports of Kaplan, Lapid and Zou (*Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*, Represent.
Theory 27 (2023), §5.4): the cuspidal data of a metaplectic tensor product of irreducible
representations are made of cuspidal data of its factors.

## Helper results

- `exists_surjective_of_quasicuspidal_subquotient`: on the covered Levi of a block shape, an
  irreducible quasicuspidal subquotient of a representation of finite length is a quotient of it
  (Bernstein and Zelevinsky, *Induced representations of reductive p-adic groups I*, 2.4 (b), in
  the form of the Library's covered splitting `kpLeviCuspidalSplitting`). The block shape is
  written as the shape `kpRootShape r I` of a set of simple roots, and Levi quasicuspidality is
  converted to standard cuspidality by `isKPStandardCuspidal_of_isKPLeviQuasicuspidal`.
- `isSubrepresentation_kpNormalizedInduction_of_jacquet_hom`: Frobenius reciprocity on a cover.
  If \(\pi\) is irreducible and \(q\) is a nonzero map from the normalized Jacquet module of
  \(\pi\) along \(C\) to \(Z\), then \(\pi\) embeds in the normalized induction of \(Z\). The map
  corresponding to \(q\) under `kpNormalizedFrobenius` is nonzero, and a nonzero intertwiner out
  of an irreducible representation is injective.
- `heq_eqRec_kpFamilyRep`, `kpFamilyRep_property_of_heq`, `nestedRankRep_heq`: the member
  `nestedRankRep B S K H c ε D α i j` of a flattened family \(\alpha\) in the inner coordinates
  \((i, j)\) is the member of \(\alpha\) at the flattened index `B.flattenBlockEquiv S ⟨i, j⟩`,
  transported along the equality of ranks `B.flatten_size_flattenBlockEquiv S ⟨i, j⟩`, so every
  property of the members transfers.
- `isIrreducible_nestedRankRep` and `isKPQuasicuspidal_nestedRankRep`: irreducibility and
  quasicuspidality of the members of a flattened family pass to its members in the inner
  coordinates.

## Main theorem

`isKPWeakCuspidalSupport_of_refinedCoveredInduction`. Assume:

- \(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) is a metaplectic tensor product
  (`IsGenuineMetaplecticTensorProduct`, with map data `m` whose cochain is \(1\)) of irreducible
  genuine representations \(\pi_i\) on the covered Levi of \(B\);
- for every block \(i\), the normalized Jacquet module of \(\pi_i\) along `S i` has finite
  length, and irreducible smooth representations of the covered Levi of `S i` are admissible;
- \(X\) is an irreducible, admissible, quasicuspidal (`IsKPLeviQuasicuspidal`) genuine
  representation of the covered Levi of \(C\), and \(\iota\) is a nonzero map from \(\tau\) to
  the normalized induction of \(X\) from the covered Levi of \(C\) to the covered Levi of \(B\)
  (`refinedCoveredInductionFunctor`);
- `mᵢ` and `m₀` are map data with cochain \(1\) for the shapes `S i` and \(C\).

Then there are a family \(\alpha\) of irreducible genuine representations of the covers of the
blocks of \(C\) and a character \(\omega_0\) of the centre such that \(X\) is the metaplectic
tensor product of \(\alpha\) with central character \(\omega_0\), and, for every block \(i\) of
\(B\), the multiset of the weak equivalence classes (`kpWeakClassOf`) of the members
`nestedRankRep B S K H c ε D α i j` of \(\alpha\) in the subblocks of \(i\) is a weak cuspidal
support of \(\pi_i\) (`IsKPWeakCuspidalSupport`).

`exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction` has the same hypotheses and
records the witnesses of these weak cuspidal supports explicitly: for every block \(i\) it gives a
character \(\omega_i\) and an irreducible quasicuspidal genuine representation \(Z_i\) of the
covered Levi of `S i` that is the metaplectic tensor product (for the map data `mᵢ i`) of the
members of \(\alpha\) in the subblocks of \(i\), with \(\pi_i\) embedded in the normalized
induction of \(Z_i\) along `S i`. The main theorem is deduced from it.

## Proof

1. The adjunction `refinedCoveredFirstAdjunction` between the normalized relative Jacquet functor
   `refinedCoveredFineJacquetFunctor` and `refinedCoveredInductionFunctor` turns \(\iota\) into a
   map \(\varphi\) from the relative Jacquet module of \(\tau\) to \(X\). It is nonzero: by
   `Adjunction.homEquiv_unit`, \(\iota\) is the unit followed by the induction of \(\varphi\),
   and induction preserves zero morphisms (`refinedCoveredInduction_preservesZeroMorphisms`).
2. `exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient` gives a family
   \(\alpha\) of irreducible representations with \(X = (\alpha)_{\omega_0}\) and, for every block
   \(i\), a metaplectic tensor product \(Z_i\) of the members of \(\alpha\) in block \(i\) that is
   a subquotient of the normalized Jacquet module \(r(\pi_i)\) of \(\pi_i\) along `S i`.
3. Since \(X\) is quasicuspidal and the members of \(\alpha\) are irreducible,
   `isKPQuasicuspidal_factor_of_kpMetaplecticTensor` makes every member of \(\alpha\)
   quasicuspidal. Then `kpMetaplecticTensor_quasicuspidal` makes every \(Z_i\) quasicuspidal on
   the covered Levi of `S i`.
4. \(Z_i\) is irreducible (the first clause of `IsGenuineMetaplecticTensorProduct`), so by
   `exists_surjective_of_quasicuspidal_subquotient` it is a quotient of \(r(\pi_i)\), which has
   finite length. The quotient map is nonzero because \(Z_i\) has a nonzero vector
   (`FiniteIndexRestriction.exists_ne_zero`).
5. By `isSubrepresentation_kpNormalizedInduction_of_jacquet_hom`, \(\pi_i\) embeds in the
   normalized induction of \(Z_i\). This proves the factor-data theorem. For the main theorem, the
   data `S i`, `mᵢ i`, the central character of \(Z_i\), the members of \(\alpha\) in block
   \(i\) and \(Z_i\) witness `IsKPWeakCuspidalSupport`.
