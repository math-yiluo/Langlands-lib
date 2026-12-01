# Tensors refining to a first Chern class under two reduced morphisms

Let \(R\) be a local Artinian \(\mathbb Q\)-algebra and \(I\subset R\) an
ideal with \(I^2=0\). Let \(A,B,A',B'\) be abelian schemes over \(R\), with
finite affine covers \(U,V,U',V'\), and write \(H^1\) for first de Rham
cohomology on these covers. `deRhamPullbackH1` is the corrected degree-one
pullback along a morphism of the reductions modulo \(I\).

`tensorMap_deRhamPullbackH1_eq_of_pullbackIso` takes the following data:

- morphisms \(a_1,a_2\colon A'_0\to A_0\) and \(b_1,b_2\colon B'_0\to B_0\) of
  the reductions;
- morphisms \(n_1,n_2\) from the reduction of \(A'\times B'\) to that of
  \(A\times B\) over \(R/I\), such that \(n_k\) composed with the reduced
  projections is \(a_k\), respectively \(b_k\), composed with the reduced
  projections (`fstReduction`, `sndReduction`);
- a line bundle \(L\) on \(A\times B\) with an isomorphism
  \((r\circ n_1)^*L\cong(r\circ n_2)^*L\), where \(r\) is the closed immersion
  of the reduction.

If the cross cup product of \(t\in H^1(A)\otimes H^1(B)\) refines to the first
Chern class of \(L\), then
\[
(a_1^*\otimes b_1^*)(t)=(a_2^*\otimes b_2^*)(t).
\]

`tensorMap_compatiblePullback_eq_of_pullbackIso` is the same statement on
covers of \(A'\) and \(B'\) that carry compatible chart assignments for both
pairs of maps (`CompatibleDeRhamCharts`). There the pullbacks are the
corrected Čech pullbacks on those charts.

## Proof

On covers with compatible charts:

1. `exists_refinementH2_crossCupH1_eq_of_pullbackIso` gives a refinement of
   the product cover on which the two refined cross cup products agree. Its
   hypotheses on the factors come from `refinedFirstPullback_reduced` and
   `refinedSecondPullback_reduced`.
2. The product has a global frame of relative differentials
   (`exists_abelianProductFrame`), so refinement is bijective on \(H^2\)
   (`refinementH2_bijective`).
3. The cross cup product is injective (`crossCupH1_injective_abelian`).

For arbitrary covers, choose a refinement of \(U'\) compatible with \(a_1\),
then a refinement of it compatible with \(a_2\)
(`nonempty_reducedChartRefinement`), and the same for \(V'\). On these
common refinements, `deRhamPullbackH1_on_refinement` expresses all four
pullbacks as corrected Čech pullbacks with compatible charts. The degree-one
refinement maps are bijective
(`CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective`), so their tensor
product is injective, and the identity on the common refinements gives the
identity on \(U'\) and \(V'\).
