# The two Weyl quotients in a truncated pairing

`truncatedGram` integrates one truncated Eisenstein family times the conjugate of another on the norm-one rational quotient. `weylGram` is the finite sum of induced inner products weighted by the two scattering expansions and multiplied by the coroot covolume. It depends on the two Weyl indices and the two spectral coordinates.

`TruncationEstimate.weyl` specializes `TruncationEstimate` from `KPRankTwoTruncationEstimate` to the minimal parabolic with one simple root and a nonidentity self-Weyl map. It assumes the spectral line chart evaluates to the given coordinate on the simple coroot, and the truncation point is $R$ times that coroot. It gives `WeylEstimate` for the actual truncated pairing and the four indicated Gram coefficients, with the exponential bound on the nonsingular part of each compact square.

The proof uses `exists_signIndex` separately on the two lists of Weyl parameters. These identifications are fixed before choosing the square. `minimal_weyl_target` excludes other standard targets. The denominator product has just one factor, evaluated by `signed_frequency`. Linearity in the truncation point makes the exponent $R$ times this denominator. Applying `weylEstimate_of_sum` gives the two quotients at the difference and the sum of the spectral coordinates.
