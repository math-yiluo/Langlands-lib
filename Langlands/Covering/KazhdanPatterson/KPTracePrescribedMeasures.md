# Simultaneous central measure choices in the restricted product

For trace cover data over a totally complex number field in rank $r+1$ with $0<r$, choose a finite set of finite places and a component at each selected place. `PrescribedMeasuresStatement` gives families $m,p$ of local Haar measures on the linear and covering centres with the following properties.

* `PrescribedMeasures` holds at the selected finite places and all infinite places.
* `ProjectedMeasures` holds. At every place, projecting $p$ gives the image of $m$ under $q$-th powers, where $q=n/\mathrm{kpCenterDegree}(r+1,n,c)$. At all but finitely many places, the linear level has central mass one, its preimage has covering central mass one, and a central element lies in the level exactly when its $q$-th power does.

## Proof

`central_pow_integral` writes the linear centre in scalar coordinates. The diagonal criterion reduces integrality to membership in the unit group of the valuation ring. This property is equivalent to membership for any positive power. `normalize_central_level` uses the equality of pushforwards to identify the two level masses. The linear central level is compact open and contains the identity, so the common mass is finite and positive. Multiplying both measures by its inverse preserves the projection equation.

`exists_localPrescription` uses `normalizedArch` at infinity and `exists_finiteMeasures` with `normalizedFinite` at selected finite places. Elsewhere `exists_trivial_component` gives auxiliary local data for the same finite construction, followed by the common rescaling at the integral level. Finally `prescribedMeasures` chooses the families and uses the cofinite agreement of the adelic levels with the integral subgroups.
