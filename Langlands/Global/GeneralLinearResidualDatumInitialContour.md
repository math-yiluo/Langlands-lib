# The initial Weyl integral in singleton interval coordinates

`exists_initialPairing` computes the Gram pairing of two projected translates of the packet of a fixed cuspidal datum section. The block realizations are trivial on their split centres. The contour, its target chart and a positive constant $c$ work simultaneously for all smooth compactly supported profiles, all pairs of shifts $y,z$, and every real centre $u$ whose inverse chart coordinate is regular.

The pairing is $c$ times `DatumGramContour.initialPairing`. This is the average over the standard compact subgroup of the sum over matching Weyl representatives of
\[
 \overline{\int K_i(k,u,x)\,\chi_y(u+ix)\,
              \chi_{-z}((u+ix)\circ\tau_i)\,dx}.
\]
Here $x$ ranges over the rank-weighted real centre hyperplane with additive Haar measure, $\chi$ is `heightShiftCharacter`, and `initialKernel` is the conjugated untranslated kernel from `DatumGramContour.kernel` expressed in the new coordinates. `weylOrder` chooses a size-preserving $\tau_i$ from `exists_target_permutation` for each representative.

The proof combines `exists_datumGramContour_coroot` with `integral_imaginaryEquiv`. The source determinant parameter is $u+ix$ by `source_eq_centres`. The target exponent is the negative conjugate of the permuted tuple. `weylHeightTest_conj` identifies the translation factors. This calculation keeps the compact integral outside the sum and the centre integrals. It does not interchange the integrals or assert a meromorphic continuation.
