# Simultaneous expansion from separate fibre sums

`KPSphericalCuspidalFamily.FibreLabels L d` describes a fixed real label on
each lift fibre. Two cuspidal indices have equal labels precisely when their
fibres coincide. Each covering index in a fibre bears its label. There is no
condition on covering indices outside all fibres.

`CompatibleFibres.exists_labels` constructs these labels when the fibres lie
in a countable subset of the covering indices. From each distinct nonempty
fibre choose one element. Compatibility implies that intersecting fibres
coincide, so this choice distinguishes all nonempty fibres. Use `none` for
the empty fibre and inject the resulting countable option type into the
reals through the naturals. Extend the label to the covering side by choosing
any containing fibre and using zero outside the union.

`FibreLabels.assemble` derives a pair of convergent spherical expansions at
any real label $t$ and complex scalar $z$. Its input consists of separate
weights $w_i$ summable on the respective fibres $L_i$. If a nonempty fibre
has label $t$, choose a representative $k$ and extend $z w_k$ by zero from
that fibre. Otherwise take zero everywhere. This produces a summable covering
coefficient supported on the union. `exists_satakeExpansion` then supplies
the linear coefficients and the equality of the two Hecke sums.

For each index $i$ the theorem gives a representative $j$ with the same
parameters such that the covering coefficients on $L_i$ are $w_j(x)z$ at
label $t$ and zero otherwise. One can use $k$ for the selected nonempty
fibre, since its elements witness equality of the parameters. Elsewhere use
$i$ itself. The linear coefficient at the singleton datum of $i$ is the
corresponding sum over $L_j$, multiplied by $z$ and cut off by the label of
$i$. This follows by equality of fibres and scalar multiplication of the
series. No summability across labels or coherence among different choices
of weights for repeated parameters is required.
