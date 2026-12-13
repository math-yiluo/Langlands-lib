# Finite translations of compact-finite sections and residues

`kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one` proves
`KPExceptionalResidueKFiniteEquivariance` for the given restricted product cover with
finite coefficient group. Suppose a character and its exponent satisfy the Eisenstein
conditions. Assume the chamber identity and meromorphic continuation on the
archimedean compact-finite section space, a nontrivial residue filter, and the
normalized limit on that space. Then for any cover element \(h\) whose projection
\(a=p(h)\) has trivial archimedean component,
\(\theta(R(h)f)=R(h)\theta(f)\) for each section in that space.

This adapts `KPExceptionalResidueFiniteEquivariance`. Two closure properties ensure
that every section used by the argument lies in the prescribed submodule.

* Let \(C\) be the preimage of the standard archimedean compact. For \(k\in C\),
  \(a^{-1}p(k)a=p(k)\) by comparison of the finite and infinite coordinates.
  Thus \(h^{-1}kh\in C\). The orbit span of \(R(h)f\) under \(C\) lies in the image
  by \(R(h)\) of the finite-dimensional orbit span of \(f\). Together with stability
  of smooth sections, this proves `rightTranslation_mem_kpArchimedeanFiniteEisensteinSections`.
* Put \(\delta(x)=\texttt{iwasawaHeightIncrement}\ a\ (p(x))\). The same conjugation
  identity gives \(\delta(xk)=\delta(x)\) by `iwasawaHeightIncrement_mul_right`.
  Multiplication by a smooth function of \(\delta\) therefore intertwines the compact
  action and preserves its finite vectors. The smooth-section assertion follows
  from `iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections`.

The increment has finite range \(T\). Smooth interpolation gives functions \(\chi_s\)
restricting to the indicators of \(s\in T\). Use sections \(f_s=\chi_s(\delta)R(h)f\).
In the dominant chamber the flat-family identity and absolute convergence give
\[
 E(\nu,f,gh)=\sum_{s\in T}\exp\bigl(\textstyle\sum_i s_i\nu_i\bigr) E(\nu,f_s,g),
 \qquad E(\nu,R(h)f,g)=\sum_{s\in T}E(\nu,f_s,g).
\]
The meromorphic identity theorem extends both equations to the common holomorphy
domain. After normalization the finite sums have the same limit at zero since every
exponential tends to one. Uniqueness of the two limits gives the assertion.
