# Elements fixing the transformed directions

For a relative coroot family \(F\), `F.FixesDirections g` means that the
adjoint action of \(g\) fixes the following vectors pointwise, viewed in the
ambient real algebra.

* All elements of the initial Cartan on which the real parts of all selected
  roots vanish.
* Every compact direction of the selected real root triples.

Let \(P\) be the associated coroot coarsening and \(M\) its zero Levi. For
full real points, `mem_sup_center_of_fixesDirections` shows that if
\(g\in M\) satisfies this test then \(g\in M^\circ Z(M)\).

## Proof

First, trivial adjoint action in \(M\) implies centrality there. The adjoint
action on the Lie algebra of the full Levi is trivial on the split part by
Levi membership and trivial on the remaining summand by hypothesis. This
uses `isCompl_leviZeroLie_leviSplitLie`. Apply the adjoint center criterion in
the full Levi, whose density property follows from `hullTorusCentralizer`
and `leviGroup_isConnectedRealPoints`, then restrict centrality to \(M\).
This argument uses no density assumption on \(M\) itself.

Next suppose an element fixes a compact Cartan of \(M^\circ\) pointwise.
Transport that Cartan to \(M\) along `identityComponentLieAlgEquiv`. The Lie
isomorphism preserves the Cartan property, and the compactness test uses
the same involution. Since the zero Levi equals its own norm-one group, the
element belongs to the corresponding Cartan subgroup. For inner type,
`exists_cartanExponential_adjoint_eq_of_isEllipticCartan` gives a Cartan
exponential with the same adjoint action. The exponential belongs to
\(M^\circ\) by continuity of the inclusions. Its inverse times the given
element has trivial adjoint action and thus belongs to \(Z(M)\).

Finally `CayleyRelativeFamily` gives a full family in \(M^\circ\).
`CayleyTransformedCartan` constructs a compact Cartan spanned by the common
kernel and the compact directions there. Under inclusion, the inner forms
are restrictions of the selected roots and the compact directions agree
in the ambient algebra. The two conditions of `FixesDirections` therefore
fix every vector of that compact Cartan. The preceding argument applies.
