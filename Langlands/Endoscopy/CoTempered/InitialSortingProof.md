# Sorting by interchanging unlinked segments

`initialSorting` proves `InitialSortingStatement`. The common endpoint of the smaller positive data is preserved by `InitialNested.insert`. For any opposite factor, `center` converts the given doubled midpoint and length $l$ to the center $(1-l)/2$, so the GL segment ends at exponent zero.

Suppose a GL segment $Δ$ with that center precedes another such segment $Γ$. The base of $Γ$ is the twist of the base of $Δ$ by some positive integer $j$. By the two center equations, the twists of the base of $Δ$ by $\ell(Δ)-1$ and by $j+\ell(Γ)-1$ both have scalar uniformizer norm one. Strict antitonicity of the norm under twisting gives $j+\ell(Γ)=\ell(Δ)$. The support of $Γ$ is therefore contained in that of $Δ$, contradicting precedence. The same calculation with the arguments reversed excludes the other orientation. `unlinked` concludes by the orientation theorem for linked segments.

For each inverted adjacent pair, `interchange` uses `adjacentUnlinkedSegmentSwap`, maps the resulting isomorphism through the common outer functor and composes with the two given identifications. The invariant in `reorder` records an enumeration together with an equivalence from the original induction. `sort_preserves` proves that insertion sort preserves this invariant by moving across strictly inverted pairs only. Pairwise order of the resulting list gives monotonicity on the finite index type.

Finally compose the given embedding with the resulting equivalence. The full residual representation and its multiplicities have stayed fixed, so `InitialOrderingStatement` supplies the separating family of maps.
