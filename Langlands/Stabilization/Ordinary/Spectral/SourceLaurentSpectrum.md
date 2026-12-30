# Removing double vanishing on a Laurent component

Arthur, *A stable trace formula III*, §5, Lemma 5.1(a), pp. 63–69,
compares the finite spectral expansion of a discrete form with the
Fourier densities of orbital forms on a parabolic component. Here is a
conditional version on ordinary nonarchimedean source tests with the
central character prescribed. Its hypotheses concern the spectral data,
the orbital densities and the discrete form.

`SourceLaurentFamily` uses distributions parametrized by a complex torus
\((\mathbb C^\times)^I\). The component consists of tests killed by the
full rows of the outside distributions. The following are assumed.

* The number of coordinates exceeds the rank of the free height group.
  The group \(W\) acts by integral affine transformations with unitary
  translations and commutes with ambient twists in these coordinates.
* The outside span is stable under exponential twists and the distribution
  family transforms by the corresponding parameter shifts.
* The component has Paley–Wiener image the \(W\)-invariant Laurent
  polynomials. Each outside distribution and each distribution on the
  compact parameter torus lies in a span of admissible characters with
  prescribed central action as in `sourceCharacterSpan`.

Assume \(W\) finite. On the part of the component at a free height \(a\),
the transforms restrict to finite character sums by `finite_series`.
The compact central kernel thus acts by scalars on the sampled transform.
Supply Fourier densities for the unipotent forms at one central point of
each realized class above \(a\). This gives `SourceFreeExpansion`.
The rank inequality yields a nonconstant monomial invariant under
ambient twists. Since \(W\) commutes with the twists, the translates and
their inverses belong to `sourceRelativeAlgebra`. The affine action
supplies the required nonconstant circle characters. Invariant multipliers
preserve the image by `SourcePaleyWiener.multiply`, proving
`SourceLaurentFamily.orbitalSpectrum` for the translated unipotent tests
constructed from the given basis.

Finally let \(L\) be a linear form on the central test space determined
on each such part by finitely many evaluations on the complex torus.
The sample set may depend on \(a\). If \(L\) vanishes on the intersection
of the component and `doubleZeroTests`, `LocalSpectrum.remove` gives
vanishing throughout each part. The supremum decomposition by free
height proves vanishing on the whole component. This implication is
`SourceLaurentFamily.remove`. Applying it to a global discrete identity
requires establishing the stated spectral hypotheses for its local form.
