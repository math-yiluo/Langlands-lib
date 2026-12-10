# Counting covolumes over an open image

For an open homomorphism \(f:G\to D\) whose image \(J\) meets every coset
\(\Delta y\), `leftQuotientRangeHomeomorph` identifies
\((\Delta\cap J)\backslash J\) with \(\Delta\backslash D\). It applies
`leftQuotientHomeomorphOfOpenHom` to the inclusion \(J\hookrightarrow D\),
which is an open embedding because \(f\) is open.

Let \(f:G\to D\) be a continuous open homomorphism of second-countable
locally compact Hausdorff groups. Let \(\Gamma\le G\) and \(\Delta\le D\)
be discrete. Write \(J=f(G)\), \(q:G\to J\) for the surjective restriction
of \(f\), and \(\Delta_J=\Delta\cap J\) as a subgroup of \(J\).
Assume \(f(\Gamma)=\Delta\cap J\) in \(D\) and that \(J\) meets every coset
\(\Delta y\) in \(D\).

`IsCompatible.measure_univ_count_openImage` identifies the counting-normalized
mass of \(\Gamma\backslash G\) with the product of those of
\((\Gamma\cap\ker q)\backslash\ker q\) and \(\Delta\backslash D\).
The measures on the groups and quotients are supplied with their Weil
compatibilities. The measure on \(\ker q\) is the pullback of that on
\(q^{-1}(\Delta_J)\) along the open kernel inclusion. The measure on \(J\)
is the pullback of the ambient measure on \(D\), and is also the pushforward
of the compatible measure on \((\ker q)\backslash G\).

The proof applies `IsCompatible.measure_univ_count_fibration` to \(q\).
The rational-image condition gives \(q(\Gamma)=\Delta_J\).
Counting measure pulls back to counting measure along the restricted
inclusion. `IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq` then identifies
the two base measures under `leftQuotientRangeHomeomorph`, so their total
masses agree.
