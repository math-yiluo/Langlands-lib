# Ordinary Fourier pieces on the source in a second spectral basis

Arthur, *A stable trace formula III*, §5, pp. 62 and 69–70, changes
spectral and orbital bases in part (b) of Lemma 5.1. This module gives
a sufficient condition for the density step before (5.5) on a component
of ordinary source tests. The condition describes both the initial
integrals and how their spectral distributions change coordinates. It
requires no identification of parameter tori of different components.

Fix a free height and write \(A\) for `sourceFreeComponent`. A member
of `sourceSpectralPieces` is a linear form on \(A\) represented by
integrating the full source row of distributions \(\psi_s\) against an
integrable complex weight on a finite dimensional compact torus. Haar
measure there has the same mass as the measure on the target torus.
For each \(s\), modulo the span of the outside distributions, require
\[
  \psi_s = \sum_i c_i(s)\,\varphi_{e(t_i\sigma_i(s))},
\]
where \(e\) is `Torus.unitaryPoint`, the sum is finite, each \(c_i\)
is continuous, the \(t_i\) are fixed unitary points of the target torus
and the \(\sigma_i\) are continuous surjective homomorphisms. The
families, number of summands and input torus can vary with the form.

For a `SourceLaurentFamily` and target Haar measure,
`SourceLaurentFamily.density_of_pieces` gives a Fourier density for the
restriction of any form lying after restriction in the span of these
pieces. Indeed, evaluation on a component test kills the outside span.
The unitary transform is continuous by its finite character expansion.
Consequently the input integrand is integrable by compactness. The
affine maps preserve measure by the Haar mass condition and translation
invariance. `FourierDensity.reindex` applies, and membership in the
submodule of forms with integrable density passes to sums and multiples.

At a fixed central point, `SourceLaurentFamily.density_of_basis` then
changes the unipotent basis of `sourceOver X {1}`. Each new basis
vector is expanded in the old finite basis and evaluated on the same
translated invariant test. Thus the input expansion for one basis gives
the required densities for every other basis. Identifying a particular
endoscopic basis and proving the input expansions remain additional
mathematical requirements.
