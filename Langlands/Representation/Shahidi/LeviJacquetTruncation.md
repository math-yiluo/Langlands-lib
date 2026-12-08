# Compact open truncations of the rectangular radical

For a \(p\)-adic field \(F\), put \(X=\operatorname{Mat}_{r\times c}(F)\) and
\(D=N_r(F)\times N_c(F)\). A compact subset of \(D\) is contained in a product
of compact open subgroups, by compact containment in each upper unipotent
group.

Let \(\Gamma\subset D\) be compact open and let \(C\subset X\) be compact.
The images of \(C\) under \(x\mapsto \left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\)
and \(\Gamma\) under the block diagonal inclusion are compact in \(N_{r+c}(F)\).
Choose a compact open subgroup containing both images using
`upperUnipotentCompactContainment`. Its preimage under the rectangular
inclusion is open and additive. The upper right block gives a continuous
left inverse, so the inclusion is a closed embedding and the preimage is
compact. Conjugation by each block diagonal matrix gives exactly the
prescribed \(\Gamma\)-action on \(X\), hence preserves the preimage.

The union of two compact Levi thresholds fits in one compact open subgroup
of \(D\). Applying the preimage construction to this subgroup and the union
of the two additive thresholds proves `HasCommonAdmissibleTruncations` for
the Jacquet action in either block order.
