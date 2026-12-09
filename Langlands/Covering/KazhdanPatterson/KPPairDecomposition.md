# An irreducible representation with a tensor uniform Jacquet module embeds in a product

## Main result

`kpPair_decomposition`: let \(T\) be an irreducible genuine representation of the cover of
\(\mathrm{GL}_{(p+q)d}\) whose normalized Jacquet module along the uniform shape (\(p+q\) blocks of
size \(d\)) is a metaplectic tensor product of irreducible quasicuspidal letters
\(\lambda_0,\dots,\lambda_{p+q-1}\). Then \(T\) is a subrepresentation of a product \(x\times y\)
(`IsKPInducedProduct` for the pair shape \((pd,qd)\)) of irreducible genuine representations \(x\)
and \(y\) of ranks \(pd\) and \(qd\), whose normalized Jacquet modules along the uniform shapes are
metaplectic tensor products of \(\lambda_0,\dots,\lambda_{p-1}\) and of
\(\lambda_p,\dots,\lambda_{p+q-1}\).

This is the covering analogue of the familiar step of Zelevinsky's theory: an irreducible
representation whose Jacquet module is a single word embeds in a product of the representations
determined by the two halves of the word.

## Proof

By Frobenius reciprocity \(T\) embeds in the induction of its (cuspidal, irreducible) uniform
Jacquet module (`isSubrepresentation_kpNormalizedInduction_of_jacquet_hom`). Inducing in stages
through the covered Levi of \((pd,qd)\), \(T\) embeds in the induction of an irreducible subquotient
\(Y\) of the relative induction; \(Y\) is admissible, hence a metaplectic tensor product of
irreducible \(x\) and \(y\) (`exists_isGenuineMetaplecticTensorProduct_of_isAdmissible`). The
Frobenius quotient (`kpNormalizedJacquet_hasInducingQuotient`) and the parabolic stages
(`kpLeviParabolicStages`) give a surjection from the uniform Jacquet module of \(T\) onto the
refined Jacquet module of \(Y\); as the source is irreducible and the target nonzero
(`KPCuspidalInductionSubquotient.uniformJacquet_nontrivial`), it is an isomorphism. The length
formula `kpMetaplecticTensorJacquetLength` and `kpNestedJacquet_isGenuineMetaplecticTensorProduct`
then identify the Jacquet modules of \(x\) and \(y\). The auxiliary `homOfPullback`,
`exists_surjective_of_pullback` and `nonempty_iso_of_pullback` move morphisms across pullbacks along
isomorphisms of topological groups.

## Further result

`kpUniformPair_jacquet_length`: the uniform Jacquet module of a product of two irreducible
quasicuspidal representations of rank \(d\) has length two (the geometric lemma for the cuspidal
induction of the uniform covered Levi; Kaplan, Lapid and Zou, §5.5, Proposition 5.7, p. 1071).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §3–§5; the geometric lemma is Proposition 5.7 (§5.5, p. 1071).
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13 (1980).
