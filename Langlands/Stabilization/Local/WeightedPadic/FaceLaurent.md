# Laurent variation of relative chamber traces

Fix a twisted rational chamber system, a tempered inducing representation and a
weight block on a level satisfying `IsWeightBlock` with regular set
$S$. For a face $Q$ and a finite polynomial test operator
$T(s)=\sum_{x\in A}\chi_x(s)T_x$, take the trace of the chamber operator times
$T(s)$ and then its `faceWeight` at $Q$. This uses precisely the chamber
indices $Q\cup P$ with $P$ a parabolic for `leviRoots R Q`, and the theta
factors of that smaller root system.

`FaceLaurentStatement` says this scalar function is continuous on $S$ and
is given there by a single quotient of Laurent polynomials in the phases
$\chi_x(s)$ with denominator nonzero throughout $S$. It makes no assertion
about continuation across its complement.

This is an internal consequence of the two standard fractions per chamber in
`BlockRegularity`, the half-shift formula of `RegularWeight` and existence of
the relative limits for smooth chamber germs. Clearing denominators separates
the phases from the displacement variable before taking that limit. The result
allows a comparison known on a dense set to extend to common regular points
when changing the base chamber in descent.
