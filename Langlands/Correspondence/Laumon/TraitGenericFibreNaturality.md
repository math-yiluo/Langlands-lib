# Naturality of the geometric generic fibre comparison

Let \(k\) be a field and let \(\Lambda\) be a commutative condensed coefficient ring.
Write \(j:\eta\to T\) for the generic immersion of the origin trait. The functor
`traitGenericFibreFunctor` takes a complex \(D\) on \(\eta\) to \(R\Gamma(\bar\eta,D)\).
The functor `traitNearbyStalkFunctor` takes a complex on \(T\) to the coefficient
complex of its identity-chart nearby stalk at `traitStrictClosedPoint`.

The components of `traitGenericFibreComparisonNatTrans` are the maps
`traitGenericFibreComparison` into the nearby stalk of \(Dj_! D\). The construction
pulls back the unit for open extension by zero and uses the equality of the two
maps from the geometric generic fibre to \(T\). The restriction from derived
sections on the geometric generic fibre to the nearby stalk is obtained from the
unit for the morphism from the closed point to the total space of the strict
chart. The composition comparisons for derived pullback and pushforward express
both steps as natural transformations.

Over a finite field, `traitGenericFibreComparisonNatIso` uses
`traitGenericFibreComparisonIso` for its components. These are the isomorphisms
whose equivariance is proved by `traitGenericFibreAction_comp_comparison`. This
naturality refines the use of the geometric generic fibre in the specialization
triangle of Fu (2014), Lemma 4.1.
