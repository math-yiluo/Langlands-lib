# Reduction of the temperedness comparison

`SphericalXiSymmetricStatement` asserts that Harish-Chandra's elementary
spherical function takes the same values at \(g\) and \(g^{-1}\) on the
zero group of an inner-type real reductive group, for the given Iwasawa
coordinates. In the compact-center setting of Knapp, *Representation Theory
of Semisimple Groups* (1986), §VII.8, (7.40)–(7.41), printed pp. 185–186,
invariance under inversion follows by realizing the spherical function as a
real diagonal coefficient of the unitary spherical principal series.

`IsTempered.isTemperedXi_of_symmetry` uses this symmetry on the zero group
to pass from the \(L^{2+\varepsilon}\) condition to the \(\Xi\) condition.
The Haar measure on the zero group is left and right invariant and
invariant under inversion. The isomorphism identifying \(K\) with its
copy inside the zero group preserves normalized Haar measures. It
transports the compact invariance and product identity of \(\Xi\) and
identifies the spans of the compact orbits. The restriction of the
representation is strongly continuous and unitary by the temperedness
hypotheses. The theorem `sphericalCoefficientBound` adapts the convolution
moment estimate in Cowling, Haagerup and Howe, *Almost \(L^2\) matrix
coefficients* (1988), Theorem 1 proof, printed p. 101, inequality (11),
and the compact reproduction in their Theorem 2 proof, printed pp. 104–105.
It uses the spherical product identity and the diagonal \(L^p\) condition on
the second vector to give a pointwise bound with a constant depending on
the two \(K\)-finite vectors. The argument applies to unitary
representations with the stated coefficient integrability.

`temperedLpXiReduction` proves `TemperedLpXiReductionStatement`. Given
symmetry and \(L^p\) integrability of \(\Xi\) on the zero group for every
real \(p>2\), the converse follows from the pointwise bound by
\(\Xi\) and the domination property of \(L^p\). Knapp (1986), §VII.8,
(7.48), printed p. 188, supplies the integrability input in the proof of
Theorem 8.53 (d) \(\Rightarrow\) (a), printed pp. 260–261. The Lean
reduction gives `TemperedLpXiStatement` with both spherical hypotheses
on the zero group.
