# The split torus of line bundles trivial on the normalization

`Langlands.AbelianScheme.nodalPicardKernel` proves
`Langlands.AbelianScheme.NodalPicardKernelStatement`. The proof constructs a
Picard class on \(X \times_k G\) for a split torus \(G\). For any test scheme
\(T\) over \(k\), its specializations identify \(G(T)\) with the kernel of
the map from the Picard group of \(X \times_k T\) modulo pullbacks from \(T\)
to the product of the corresponding groups of the normalization components.
[Statement](NodalPicardKernelStatement.md)

## Gluing by branch ratios

For \(Y=X\times_k T\), each node has two branches from \(T\) into the
base-changed components, with a common composite into \(Y\).
`NodalNormalization.isPinching` proves the equalizer for functions on each
open of \(Y\). It expands functions on a product of affine opens in a basis
of the section ring on the \(T\) factor, applies the original equalizer to
each coefficient, then passes to basic opens and uses sheaf gluing.
[Base change of the equalizer](Pinching/BaseChange.md)

Given a global unit \(w_e\) on \(T\) for each node \(e\), `Pinching.K` is the
sheaf of families of component functions whose value at the true branch of
\(e\) is \(w_e\) times the value at the false branch.
`NodalNormalization.hasLocalUnits` constructs sections of this sheaf with
unit components locally. It uses Chinese remainder interpolation at
the distinct rational branches and localizes the componentwise product of
lifts for \(w\) and \(w^{-1}\). Dividing by such a section reduces the twisted
relation to the equalizer for functions, which makes the section a free local
generator. Thus the sheaf is invertible.
[Twisted modules](Pinching/Basic.md) · [Local generators](Pinching/LocalUnits.md)

`NodalNormalization.glueUnits` takes the Picard class of this sheaf. It is
multiplicative by componentwise multiplication of local generators, and
the component projections trivialize its pullbacks to the normalization.
Pulling back along a change of test scheme pulls back the node units
(`Pinching.Map.pic_map`). Conversely, choose trivializations of the
component pullbacks of a line bundle that is trivial there. The ratios
of the two branch values of a local frame are independent of the frame,
so they glue to units on \(T\). The functions given by those
trivializations give local frames of the twisted module with the same
transition functions as the original line bundle.
[Picard classes](Pinching/Picard.md) · [Functoriality](Pinching/Pullback.md)

A choice of one unit \(a_i\) on \(T\) for each
component gives a trivial bundle when the node units are the ratios
\(a_{\beta(\mathrm{true},e)}/a_{\beta(\mathrm{false},e)}\).
Every node labeling with trivial Picard class has this form. A global frame
of the trivial twisted module projects to units on the base-changed
components. `NodalNormalization.surjective_componentUnits` uses
`isIso_pushforwardUnitMap_pullback_snd` for the smooth proper geometrically
connected components to pull those units back from \(T\). The defining
branch equation then gives the ratios of the \(a_i\).

## Choice of coordinates and the universal class

`NodalNormalization.exists_spanningEdges` gives a set \(F\) of nodes
connecting all components on which every assignment of ratios in a
commutative group can be realized by vertex labels. The proof descends
component indicators to idempotents to show that the full dual graph is
connected. It chooses \(F\) of maximal cardinality among sets with the
ratio realization property. If a node outside \(F\) joined two sides of a
cut respected by \(F\), multiplying the vertex labels on one side by a
single factor would permit any ratio on the new node while preserving all
the ratios on \(F\). This would contradict maximality.
[Spanning edges](Pinching/Graph.md)

`torusRatios` uses `splitTorus.pointsEquiv` to identify a point of the split
torus with a unit for each node outside \(F\), using a finite enumeration
of that complement. It assigns \(1\) on \(F\). The class `torusFamily`
applies `glueUnits` to the extended ratios of the identity morphism of
the torus, regarded as the universal point. Pullback of twisted modules
and naturality of the coordinate equivalence identify the specialization
at \(x\) with `glueUnits` applied to `torusRatios` of \(x\). Multiplicativity
and triviality on the components follow.

If a class pulls back to classes from \(T\) on each component, restricting
to the two branches of each node shows that the corresponding base classes
coincide at its endpoints. Connectedness makes them all one class \(M\).
Dividing out the pullback of \(M\) leaves a class represented by node units.
The ratio realization property removes the units on \(F\) by division by
a family of component ratios, which has trivial Picard class. The
remaining labels give a point of the torus.

For uniqueness, suppose the specialization at \(x\) comes from a class
\(M\) on \(T\). For each node \(e\), its common map \(T\to Y\) is a section
of \(Y\to T\) and factors through a normalization component. Pullback
along this map shows that \(M\) is trivial. The node units of \(x\) are then ratios
of component labels, and these labels agree across \(F\) because the
prescribed ratios there are \(1\). Since \(F\) connects all components,
the ratio at \(e\) is also \(1\). Proving this for every \(e\) includes
the case of an empty node set. The coordinate map is injective, so \(x=1\).

## Mathematical origin

Bosch, Lütkebohmert and Raynaud compute the torus kernel on the Picard
scheme from the quotient of the normalization's units by the curve's
units and relate its rank to the cohomology of the dual graph.
The proof here realizes the unit-ratio computation with invertible
sheaves on \(X\times_k T\) and uses the cardinality of the complement of
\(F\) for \(r\). See *Néron Models*, Springer 1990, §9.2, Example 8,
printed pp. 246–247, source `bosch-lutkebohmert-raynaud-1990-neron-models`.

The twisted module is the line bundle construction for a pinching by
projective module patching. See Ferrand, *Conducteur, descente et
pincement*, Théorème 2.2(iv) and Remarque 2.3(b), printed pp. 559–560,
and the unit gluing example in §6.2, printed p. 574, source
`ferrand-conducteur-descente-pincement-2003`. For the calculation of the
Picard group kernel for one gluing over an algebraically closed field,
see the Stacks Project, *Algebraic Curves*, Lemma 15.5 (tag 0C1M),
source `stacks-project-ed88ff78-algebraic-curves`.
