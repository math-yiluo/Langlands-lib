# Removing a decaying error on the truncation ray

`ImaginaryExpansion R₀ f` means that on \(R>R_0\) the function agrees with a
finite sum of polynomials times exponentials with purely imaginary exponents.
`ImaginaryExpansion.of_ray` restricts a polynomial exponential on a vector
space to the ray \(R Y\) when the exponents are imaginary on \(Y\).

`ImaginaryExpansion.eq_zero` proves that if \(f(R)\to 0\) then \(f\) vanishes
for every \(R>R_0\). Start the arithmetic progression \(R+n\) at the desired
point. The sequence satisfies a homogeneous shift recurrence with roots of
modulus one by `IsPolyExpWithin.exists_seqShift_annihilator`. Apply
`norm_le_of_aeval_seqShift_prod_eq` with zero forcing and evaluate at index
zero.

`CompactDiagonal.exact_of_imaginary` applies this observation to the
Maass–Selberg estimate in `CompactDiagonal`. At each fixed nonzero real
parameter \(s\), the main term is affine in \(R\) plus two multiples of
\(e^{\pm 2 i R s}\), from `pairedPole` at \(R/\pi\). Subtracting it preserves
the imaginary expansion. The compact estimate at radius \(|s|\) gives decay
of the difference. Hence the main term is exact on the whole open ray if
the diagonal pairing has such an expansion there. The conclusion uses the
threshold of the expansion and is independent of the decay constants.
