# The unramified block-swap scalar

In the normalized unramified principal series, evaluation at the identity
detects the spherical line. On the translates of a normalized vector, its
scalar values are those of the scalar Borel spherical section. The comparison
uses the Borel covariance law and the Iwasawa decomposition. The two
expressions for the square root of the modulus agree because the sum of the
positive-root order differences has coefficient \(r-2i\) at diagonal index
\(i\) for the group of rank \(r+1\).

On the block Weyl cell, the two scalar Borel tests and the balanced parabolic scalar give the spherical section of the full Borel induction. Its tuple is the concatenation of the two original tuples, with all entries of the first multiplied by \(q^{-s}\). With both original tuples trivial, the block-swap Gindikin–Karpelevich product is
\[
\left(\frac{1-q^{-1-s}}{1-q^{-s}}\right)^{(m+1)(n+1)}.
\]
The algebraic evaluation tests apply to the weak intertwining integral by compact averaging and change of variables, as in `shahidiIntertwining_eval_linear`.

The intertwiner preserves right compact invariance by uniqueness of the weak representing vector. Target covariance makes its value at the identity fixed under the two Levi maximal compacts. The projections onto the two spherical lines tensor together to show that this value is the scalar test times the reference tensor. Iwasawa decomposition then determines the reversed section at every group element.

The normalized root factors use the local spherical normalization in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, pp. 606–607. The exchanged rectangular integration coordinates are those of Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*, equation (0.1), printed pp. 71–72.
