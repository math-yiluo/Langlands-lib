# Compact-finite sections for minimal pairs on a cover

In a minimal parabolic pair the lifted zero Levi \(\widetilde M\) is
contained in the lifted maximal compact \(\widetilde K\). Both groups
are compact Hausdorff because the finite cover is proper and the
corresponding base subgroups are compact.

`finiteDimensional_inducingSpace_of_minimal` applies
`finiteDimensional_of_compact_unitary_irreducible` with Haar measure
on \(\widetilde M\).
`exists_continuousCoverCompactSection_of_minimal` applies
`exists_compactFiniteCovariantSection` to the inclusion
\(\widetilde M\to\widetilde K\). The section has right covariance
under \(\widetilde M\), a finite-dimensional span of left translates,
and nonzero value at the identity.

`extendCoverCompactSection_of_minimal` gives the normalized induced
section \(g\mapsto e^{-(\nu+\rho)(H(g))}s(\kappa(g))\), with lifted
Iwasawa coordinates \(\kappa\) and \(H\). Smoothness follows from
smoothness of the split coordinate and the finite-orbit smoothness
theorem for the compact coordinate. Right multiplication by
\(m\widetilde a_X n\) multiplies the compact coordinate by \(m\)
and adds \(X\) to the split coordinate. This gives right covariance,
as in Knapp, *Representation Theory of Semisimple Groups* (1986),
Chapter VII, equation (7.2).

On the lifted maximal compact this extension restricts to \(s\).
The orbit span in the common smooth compact carrier injects into
the span of the translated functions, so the resulting section is
compact-finite. In particular there is a compact-finite vector in
that carrier with nonzero value at the identity.

Bernstein–Krötz use a compact-finite seed normalized at the identity in
§12.1.4 of *Smooth Fréchet Globalizations of Harish-Chandra Modules*.
Compact Levi averaging and finite translation span supply this input for
the vector-valued minimal compact picture on a finite central cover.
