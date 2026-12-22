# Matching from a real K-space to a fixed datum

This construction uses the real K-spaces and the transfer equations of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11 and I.2.3–8. Fix analytic data `C` for the K-space and a single auxiliary extension with stable data `S`, model `W`, convergence `k` and stable rational representatives `T`. For each component, `RowData` records a norm chart with its determinant, a choice of rational representatives on each matching locus, and factor values on matching pairs. These inputs specify the equations. Their compatibility across components is not proved here.

`KOrbital.matching` sums the component equations on the target indices regular for every component. `row` computes the sum in terms of `Component.contribution`. For a target point $\delta$ and component $i$, the latter is

$$
 |d_i|\,D_{\rm aux}(\delta)^{1/2}\,\mathrm{transferSum}_i(\delta,f_i),
$$

where $d_i$ is the determinant in the norm data. The raw sum uses full centralizer integrals. This identity follows by applying `ArchIntegrals.row_transferSum` to each summand of `ArchOrbital.Family.row`. An empty set of rational representatives contributes zero.

For `exists_matches`, assume componentwise existence of raw matches (`Component.RawExists`) and equality of the projected and upstairs discriminant roots on the chosen stable representatives (`Component.SameRoots`). `ArchIntegrals.exists_of_raw` supplies normalized matches, which add to a match on the common locus. If this locus is dense and the stable orbital functions are continuous on the regular set, their vanishing there extends to the entire regular set. Thus `determines` holds, and `unique_transfer` applies linear descent, giving a unique linear map from `I C` to the stable quotient in fixed measure coordinates. Continuity of that map is a separate question.
