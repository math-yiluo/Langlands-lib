# Realizing the height character by a packet pairing

`IsDatumProfilePairing` means that a scalar function on the block heights is the
pairing of a fixed vector against translates of one smooth compactly supported
profile with a fixed section. For a cuspidal datum section with split-trivial
blocks, the functions of this form are closed under translations and finite
linear combinations. Translation acts by shifting the profile. For linearity,
`packet_linear` uses summability on the quotient to combine the series term by
term. `datumProfilePairing_linear` then uses the $L^2$ representatives and
linearity of the inner product in the second variable. Induction on the span
gives `IsDatumProfilePairing.span`.

`exists_normalized_datumProfilePairing` applies this closure to the witness of
`HasDatumHeightExponent.exists_eigenfunction`. Choose a point $x$ with
$g(x)\ne 0$, translate by $x$ and divide by $g(x)$. The resulting profile has
pairing $\exp(-\sum_i s_i w_i)$ at the projected shift of every $w$, in
particular one at zero. The section and the paired vector are unchanged.
