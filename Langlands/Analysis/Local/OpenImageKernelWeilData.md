# Kernel Weil data for counting covolumes

Let \(f:G\to D\) be a continuous open homomorphism of second-countable locally
compact Hausdorff groups with \(D\) abelian. Write \(q:G\to f(G)\) for its
surjective restriction, \(K=\ker q\), and \(\Gamma\le G\) for a discrete
subgroup. For given Haar measures on \(G\) and \(D\),
`OpenImageKernelWeilData` packages a two-sided Haar measure on \(K\), a
compatible measure on \(K\backslash G\) that maps to the restriction of the
target Haar measure to \(f(G)\), and a compatible counting quotient measure
on \((\Gamma\cap K)\backslash K\).

`IsCompatible.isMulRightInvariant` derives ambient right invariance from a
compatible quotient measure. The proof tests translated and untranslated
ambient measures against compactly supported continuous real functions. The
Weil formula reduces their equality to right invariance on the quotient.

Given a compatible counting quotient measure for \(\Gamma\backslash G\),
`nonempty_openImageKernelWeilData` applies `exists_isCompatible_ker_map_eq` to
the restriction \(q\) and `compatibleMeasureExists_counting` to \(\Gamma\cap K\).
`openImageKernelWeilData` chooses data from that existence result.

If \(\Delta\le D\) is discrete, \(f(\Gamma)=\Delta\cap f(G)\), and \(f(G)\)
meets every coset \(\Delta y\),
`OpenImageKernelWeilData.measure_univ` applies the open-image Weil fibration
to express the mass of \(\Gamma\backslash G\) as the product of the
counting covolumes of \(\Gamma\cap K\) in \(K\) and \(\Delta\) in \(D\).
