# Central projection at a single rational class

Consider the central projection in Arthur, *A stable trace formula I.
General expansions*, §2, (2.4)–(2.6), and its regrouping in *A stable
trace formula II. Global descent formulas*, §1, (1.4). For an ambient
expansion \(Y\) at an ordinary label \(e\), `Y.fibreMass d` sums the
masses of the simultaneous rational classes whose semisimple image in
the quotient belongs to the rational class \(d\). Each mass includes
the inverse order of the central unit stabilizer, the raw coefficient
and the orbital measure ratio.

The support lies in the finite image of the row indices. If \(Y\)
projects to the coefficient family, summing these masses by fibres
gives \(a^G_{\rm ell}(e)\). Assume also that the rows realize the same
raw function as in `RawInvariant.Projection`.

* A nonzero fibre mass gives a nonzero row. The support clause of the
  projection implies that its semisimple lift has nonzero invariant
  weight. Together with the outside boundedness in the rational orbit
  this supplies a `BoundedRep`. This implication uses no threshold on
  \(S\) beyond the input data.
* `fibreMass_eq` matches two expansions by simultaneous rational class.
  Coverage and uniqueness give a bijection preserving the projected
  index. `RawInvariant.Projection.mass_eq` preserves the mass of each
  matched pair of rows.

Now fix a bounded lift at \(d\) and `InvariantSliceRows` there. Assume
the rational component ratio, hyperspeciality outside \(S\) and the
eventual inclusion of integral levels in the specified levels at the
component of this lift. `exists_uses` replaces just the rows over \(d\)
by equivalent rows of the slice. Its completeness permits this
replacement, and its raw compatibility preserves realization.
`selection_of_uses` and `selection_sum` evaluate the resulting sum
as the quotient weight times `W.data.term.value`. The weight is one
by ellipticity, the outside conjugator and comparison of the weights
at a bounded lift. Hence `fibreMass_eq_value` identifies the original
mass at \(d\) with this normalized rational orbit sum.

The orbit and rational component denominator in `InvariantTerm.value`
remain in force. Neither triviality of the component group nor a family
of slice choices at other semisimple classes is required.
