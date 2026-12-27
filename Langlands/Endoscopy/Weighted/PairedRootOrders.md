# Root valuations on paired toral representatives

This is the individual root calculation behind discriminant comparison, in a form applicable over the local fields of auxiliary places. Use the signed root bijection `PairedCut.index` and scaling factor `PairedCut.scale`. For a root $j$ on the second side, write $i$ for its index on the first side and $a/d$ for the scale in lowest terms.

## Units and orders

`PairedPoint.root_relation` evaluates the graph of the rational pullback on the pair of integral characters $d\beta_j$ and $a\alpha_i$. This gives

$$dY(\beta_j)=aX(\alpha_i).$$

Under lattice compatibility there is a common denominator $n$ for both directions of the character correspondence, prime to the characteristic $p$. The root scale bounds in `RootScaling` show that $d$ and $|a|$ both divide $2n$. Since there is a root $i$, its reflection has order two and the Weyl group order is even. The assumed Weyl condition therefore makes $2n$ prime to $p$. This uses a root only when one is being evaluated. The two coefficients in the displayed equality thus have valuation zero, giving `PairedPoint.root_order` for any additive valuation with values in the extended reals.

## Local consequences

`unitOutside` transfers the condition that all roots outside the Levi have valuation zero, using `PairedCut.second` to identify Levi membership. For `transverse`, the second root $j$ has valuation one. Its opposite also has valuation one and lies outside the Levi. Its image must then be the opposite of $i$, since it differs from $i$ and all other outside roots on the first side are units. The remaining roots on the second side are units by injectivity of the bijection.

`integral_parameter` permits the local action to be restricted along any homomorphism from the local finite quotient. The valuation equality implies regularity on the second side, while `PairedPoint.fixed` and `PairedPoint.lower_bound` give the Galois condition and integrality.
