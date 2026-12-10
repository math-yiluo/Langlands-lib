# Weil factorization for the norm-multiplier slice maps

Let \(D\) be the common rational norm-multiplier torus for a unitary similitude
group and its hermitian twist, and let \(T\) be the norm-one group of the
multiplier character in \(D(\mathbb A_{\mathbb Q})\). The theorem
`rationalNormMultiplierSlice_measure_univ_factorizations` assumes that each
full adelic norm-multiplier map is open and meets every rational target coset.
For a prescribed Haar measure \(\mu_T\) on \(T\), it supplies a single
compatible counting quotient measure on \(\Delta\backslash T\), where
\(\Delta\) is the rational image in \(T\).

For either source slice \(S\) with rational image \(\Gamma\), write \(p\) for the
slice homomorphism, \(K=\ker p\), and \(\Gamma_K=\Gamma\cap K\). The theorem
supplies Haar on \(K\) whose Weil quotient on \(K\backslash S\) maps to the
restriction of \(\mu_T\) on \(p(S)\). For the given compatible source quotient
and the resulting compatible kernel quotient, the masses satisfy

\[
  \nu_S(\Gamma\backslash S)
  =\nu_K(\Gamma_K\backslash K)\,\nu_T(\Delta\backslash T).
\]

The target factor is common to both formulas.

The proof uses the splitting of the norm-multiplier target in
`SimilitudeNormMultiplierSplit` and the relative torus geometry to obtain
affineness and finite type. The affine point equivalence identifies the adelic
group law with that of a subgroup of a product of commutative unit groups.
The multiplier norm kernel is closed, and its rational subgroup lies over the
discrete rational subgroup in the full adelic group. The transfer lemmas in
`SimilitudeSliceNormMultiplier` carry openness and rational coset coverage to
the slices. `SimilitudeSliceRationalImage` identifies each rational image as
the intersection of \(\Delta\) with the image of the slice map. These hypotheses
give the two product formulas by `OpenImageKernelWeilData`.
