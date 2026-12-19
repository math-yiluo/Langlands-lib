# Actual heights on G̃ and on the connected centralizer

`CentralizerHeightStatement` (module
`Langlands.Endoscopy.Weighted.CentralizerRealization`) formalizes the height
data of Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §4.3, pp. 142–144: for twisted hyperspecial Levi data on \(G\), a
point \(\eta\) with connected centralizer \(D\), a model of \(D\) in good
position, a Levi subgroup \(R\) of \(D\) and compatible Levi tori
\(A_{\tilde M}\) and \(A_R\), there are actual height data on \(\tilde G\) and
on \(D\) for the descent of weights.

## Result

- `centralizerHeight : CentralizerHeightStatement.{u, v, w, w'}`.

## Proof

The theorem `centralizerHeightReduction`
(`Langlands.Endoscopy.Weighted.CentralizerHeightReduction`) proves
`CentralizerHeightReductionStatement`: `CentralizerHeightStatement` follows from
three statements about reductive groups over local fields. The proof applies it
to their Library proofs:

1. `GroupScheme.IntegralModel.leviCocharacterIwasawa :
   LeviCocharacterIwasawaStatement`: the Iwasawa decomposition
   \(G(F)=U_\nu(F)M(F)K\) and the integrality \(u\,x\in K\Rightarrow x\in K_M\)
   along a cocharacter \(\nu\) of a Levi subgroup \(M\) whose dynamic
   centralizer is \(M\), for reductive models of \(G\) and \(M\);
2. `GroupScheme.IntegralModel.torusCentralizerModel :
   TorusCentralizerModelStatement`: reductive models, with integral points
   \(R(F)\cap\mathcal D(\mathcal O)\), of centralizers \(R\) of split tori in
   \(D\) that contain a maximal torus with a reductive model mapping to the
   reductive model \(\mathcal D\) of \(D\);
3. `GroupScheme.splitTorusRootNegation : SplitTorusRootNegationStatement`: the
   relative roots of a split torus in a connected reductive group are stable
   under negation.

All three statements are instantiated at the universe `u` of the base field.
