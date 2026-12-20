# Ordinary comparison in common cocharacter coordinates

This is the reindexing step from the single ordinary integral of Waldspurger,
*Changement de caractéristique et intégrales orbitales pondérées*, §§7.1–7.3,
pp. 1811–1812, to a class sum with the compact normalization of Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, §16, pp. 149–150.

Write \(P=T(F)_{0+}\) and \(K\) for the maximal compact of the centralizer
torus. The reduction Haar measure assigns \(P\) the mass `reductionMass e`
in character coordinates \(e\). See Waldspurger, *Endoscopie et changement
de caractéristique*, §3.1.1, p. 29. The multiplier from the Haar measure
giving \(K\) mass one to the reduction convention is
\[
  \texttt{compactRatio}(e,T)=[K:P]\,\texttt{reductionMass}(e).
\]
`compactRatio_pos` and `compactRatio_eq` follow by applying `reductionHaar`
to \(K\). `compactRatio_match` combines equality of the two indices, taken
as a hypothesis, with the reconstruction of the positive masses from the
same label.

`LabelledChart.Presents` requires an injective ordinary class index with
the image in [OrdinaryIndex](OrdinaryIndex.md), and a function on
cocharacters giving the weight on every lift in the Levi coroot lattice.
For the trivial weight one uses the constant function one. For the
geometric convention `presents_geometric` applies `OrdinaryKernelStatement`
and evaluates the inverse character on the **positive** lift of the image
of `classInvariant`. This lemma takes as input the identification of that
evaluation in the chart with the specified function. It does not determine
the normalization of the base point or prove a transfer factor formula.

`MatchingFacets` asks for equality of the two weighted integrals of the
constant facet test for any two classes admitting one common coroot lift.
It uses the respective compact ratios and a common hyperspecial point
count and dimension. This is the field-independence input. The predicate
alone imposes no geometric compatibility on the two `LieUnitFamily` data.

Given the two presentations with the same weight function on lifts,
reconstruction in both charts, invertibility of the Weyl group order,
equality of the indices and positive point count, `compared` deduces
`LieUnitFamily.Compared` from `MatchingFacets`. The proof first matches
the relations on cocharacters. `IsOrdinaryIndex.equiv` provides the
bijection. For each class a coroot lift exists and also represents its
partner. Applying the facet comparison on this lift and rewriting the
compact ratio gives the required equality. Evaluating both weights on
the lift proves equality of the character factors.
