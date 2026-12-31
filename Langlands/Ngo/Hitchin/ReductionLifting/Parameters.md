# Restriction to square-zero parameters

`Param` records a ring $C$ and a square-zero ideal $I$. For a scheme $U$ over $S$ with an additional map to $\operatorname{Spec} C$, `Agree` expresses equality of two maps over $S$ after every precomposition on which the parameter map factors through $\operatorname{Spec}(C/I)$.

For affine $U$, the isomorphism with the spectrum of the global sections gives an affine test scheme whose ideal is the extension of $I$. The map `inc` from its closed subscheme has vanishing parameter ideal. Conversely every point with this property factors through `inc`, by the pullback square for an affine quotient. Thus `Agree` is equivalent to `Same` in these coordinates. For a map between such affine schemes that respects parameters, naturality of the affine isomorphism identifies the ring map with the map on global sections, and transitivity of ideal extension gives `Test.Change`.

`Comb` and `Preserves` transport the combination law and its preservation to the original schemes. In particular `pre_base` allows precomposition with maps over a common scheme when coefficients come from that scheme. These constructions translate the affine scheme equation method to patches of a family without choosing global coordinates on the family.
