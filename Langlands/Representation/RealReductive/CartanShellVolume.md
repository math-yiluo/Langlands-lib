# Haar growth on Cartan shells

For Iwasawa coordinates \(d\) and a finite family of linear forms
\((\alpha_i)\) on the split subspace, `cartanShell d α j` consists of
elements \(k_1\exp(H)k_2\) of \({}^{0}G\), with \(k_1,k_2\) in its
maximal compact subgroup \(K_0\). The exponent lies in the split
subspace of the Lie algebra of \({}^{0}G\) and satisfies
\(\alpha_i(H)\ge 0\) for each \(i\) and \(j\le \rho(H)\le j+1\).

For a Borel Haar measure \(\mu\) on \({}^{0}G\), `CartanShellVolumeStatement` asserts that these shells are compact,
cover \({}^{0}G\), and for each \(a>2\) satisfy
\[
  \mu(\operatorname{cartanShell}(d,\alpha,j))\le C_a e^{aj}
\]
with a nonnegative real constant \(C_a\) independent of \(j\).
The theorem `cartanShellVolume` proves this for an inner-type group
with a Borel Haar measure. Its root data come from a simultaneous
eigenbasis of the positive nilpotent space, with eigenvalues
\(\alpha_i\), positive values on the chosen regular direction, and
\(2\rho(H)=\sum_i\alpha_i(H)\).

The proof uses `PositiveCartanChamberStatement` for coverage, taking
the natural floor of \(\rho(H)\). If all positive root values vanish
at a chamber exponent, the exponent commutes with the positive root
space, the centralizer of the regular direction, and the negative
root space. It belongs to the central split Lie algebra, whose
intersection with the Lie algebra of \({}^{0}G\) is trivial by the
inner-type split factorization. Thus \(\rho\) is strictly positive on
the nonzero chamber exponents. Minimizing it on the unit sphere of
the closed chamber bounds the norm of an exponent by a constant
times \(\rho(H)\). Each shell is then the continuous image of a
product of compact sets.

Taking coordinatewise integer floors covers the bounded exponent
set of a shell by unit boxes with polynomially many centers. Two
exponents in one box commute, so their exponentials differ by a
factor in the exponential image of the closed coordinate unit ball.
Each box therefore contributes a tube of the form \(K_0\exp(H)D\)
for one fixed compact \(D\). `cartanTubeVolume` bounds its Haar mass
by a constant times \(e^{2\rho(H)}\). The exponential series bounds the
polynomial factor by a constant times \(e^{(a-2)(j+1)}\).
