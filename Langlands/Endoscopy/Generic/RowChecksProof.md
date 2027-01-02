# Detecting an orbital relation by compact open indicators

`rowChecks` proves `RowChecksStatement`. The integral of $1_U$ is zero on
orbits disjoint from $U$. If $U$ contains a representative, its preimage
under the quotient orbit map is a nonempty open set. Compatibility gives
this set positive measure by `IsCompatible.isOpenPosMeasure`. Integrability
of the indicator gives finiteness, so the integral is nonzero.

Flatten the weighted rows into the finite type of pairs consisting of a
row index and a term index. Sum over the fibers of the map taking such a
pair to its orbit. Fix a term $v$ in one fiber and choose its separating
indicator $\chi$ from `RowChecks`. Terms outside the fiber vanish on $\chi$,
so the weighted sum within the fiber vanishes there. For another term $w$
in that fiber write $I_w$ for its unweighted integral. `orbitCalibration`
applied to the identity automorphism and a translation carrying the two
points to one another gives a fixed ratio. Eliminating this ratio gives

$$I_w(f)I_v(\chi)=I_w(\chi)I_v(f).$$

Multiplying by the weights and summing over the fiber, one may cancel the
nonzero $I_v(\chi)$. This gives vanishing on $f$ for each fiber and hence
for the whole sum.

If the orbits are closed, intersect a prescribed neighborhood of the point
with the complements of all the finitely many orbits missing it. Inside this
intersection `exists_compact_clopen` supplies the required set. Vanishing
on all tests then gives the checks on these indicators.
