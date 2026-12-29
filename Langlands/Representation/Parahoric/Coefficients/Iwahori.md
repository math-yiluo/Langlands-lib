# Parahoric functors for an Iwahori decomposition

Let $G$ be profinite and $k$ a field. Fix `I : Iwahori G` and
`hG : Compact.InvertibleProOrder k G`. Thus $U,L,V$ are closed,
$L$ normalizes both outer factors, and multiplication
$U\times L\times V\to G$ is bijective. The data also give an open
normal neighbourhood basis at the identity with compatible
decompositions. The results here need only the closed product and
normalization conditions. `I.isProduct` extracts the product condition
for `I.pair`. Closedness gives `I.compactSpaceL` and the subgroup
property gives `hG.subgroup I.L`. No independent choice of pro-order
hypothesis on $L$ is needed.

With `k : Type v` and `G : Type u`, `Coefficients.S k G` uses
`SmoothRep.{v,u,max u v} k G`, so the coefficient field and the group
both fit the universe for the representation spaces. Use the functors
$$
 R=\texttt{Coefficients.res I.pair hG},\qquad
 J=\texttt{Coefficients.ind I.pair hG}.
$$
By `I.project_val`, the surjection onto $RN$, followed by inclusion,
sends $x$ to $e_U(e_V x)$ for the normalized averages on the
closed subgroups themselves. The proof rewrites each average by
`Coefficients.avg_closed`. Induction takes the image of the standard
map on smooth coinduced functions, whose value at $g$ on input $f$
is $(e_U e_V(g\cdot f))(1)$. The maps on morphisms are restriction
to the image and postcomposition on functions, respectively
(`Coefficients.res_map_val`, `Coefficients.ind_map_apply`).

The following constructions specialize the results for a `Pair` by
supplying the product and subgroup facts above.

* `I.resAut hG` expresses invertibility of $e_U e_V$ on its image.
  `I.swapRes hG` and `I.swapInd hG` compare both functors with those
  obtained by exchanging $U,V$.
* `I.leftAdj hG` gives $J\dashv R$ and `I.rightAdj hG` gives
  $R\dashv J$. `I.unitIso hG` identifies the identity on smooth
  $L$-modules with $RJ$. Its forward map is the first unit and
  its inverse is the second counit (`unitIso_hom`, `unitIso_inv`).
* `ind_irreducible` gives simplicity of $JM$ for simple $M$.
  For simple $N$, `res_simple_or_zero` gives either $RN=0$ or
  simplicity of $RN$ together with invertibility of the first
  counit $JRN\to N$.
* On the finite-dimensional full subcategories use
  `Coefficients.fdRes I.pair hG` and `I.fdInd hG`.
  `fdLeftAdj`, `fdRightAdj`, `fdUnitIso`, `fdInd_irreducible` and
  `fdRes_simple_or_zero` give the corresponding conclusions.
  `Coefficients.fdResAut` and `Coefficients.fdSwapRes` use `I.isProduct`,
  and `Coefficients.fdSwapInd` also uses `hG.subgroup I.L`.
* `res_typeProjector` sends the $JM$-projector on $N$ to the
  $M$-projector on $RN$. For simple $T$ with $RT\ne0$,
  `avg_typeProjector_avg` compares the two projectors between the
  averages on $N$, using ordinary restriction to $L$ for the
  $RT$-projector. For $RT=0$ use
  `Coefficients.avg_typeProjector_avg_zero I.pair hG`.

The decomposition is that of Dat, *Finitude pour les représentations
lisses de groupes p-adiques*, arXiv:math/0607405v1, Définition 2.1,
p. 4. Compare Proposition 2.2, p. 4 and Corollaire 2.9(i–ii), p. 8
under his additional pro-$p$ hypothesis. For complex coefficients
compare Crisp, Meir and Onn, *A variant of Harish-Chandra functors*,
arXiv:1607.04486v1, Definition 2.7, p. 8, and Theorems 2.15(1–3),
p. 10 and 2.20(1–3,6), pp. 12–13. The arguments here use the
field-valued constructions in `Coefficients` for a genuine product.
