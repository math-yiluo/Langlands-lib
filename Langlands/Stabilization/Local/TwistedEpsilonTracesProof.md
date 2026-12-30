# The measured defect on an aligned family of traces

[`twistedEpsilonTraces`](TwistedEpsilonTracesProof.lean) proves
[`TwistedEpsilonTracesStatement`](TwistedEpsilonTraces.md). It gives a single
linear lift \(u\) of \(\epsilon\) to almost compact tests. The same lift works
for every trace family satisfying the spectral hypotheses. The estimates
hold on the complex span of the chosen traces. To apply them to all tempered
traces one needs that span to contain them.

## The lift and its sign

Work over a nonarchimedean local field of characteristic zero. With the
measured pair \(R\), both local induction hypotheses and the compatible
germ expansions, [`twistedMeasuredDefect`](TwistedMeasuredDefectProof.md)
gives the lift and a linear compact correction \(c\) on the test classes
vanishing near the exceptional parameters. The proof fixes these maps
before introducing the height lattice or traces. For each such \(f\),
\(u(f)\) represents \(\epsilon(f)\) and is bi-invariant under a compact
open subgroup that may depend on \(f\).

Let \(p\) be ordinary compact theta at the bottom of the recursion applied
to the top image of \(f\). Write \(b=R.\mathrm{bottom}\) and let
\(q=R.\mathrm{endoscopicClass}(f)\), the inverse image under \(b\) of the
endoscopic theta class at the bottom. For the height change \(T\) on the
Levi, write \(T_*\) for its map on classes and \(W\) for the reindexed
orbital chart. Linearity of \(b^{-1}\) and \(T_*\), together with
`HeightChange.compact`, gives
\[
 T_*\epsilon(f)=T_*(b^{-1}p)-T_*q+W.\mathrm{ofCompact}(c(f)).
\]
The minus sign before the proper sum on p. 976 of Mœglin–Waldspurger
VIII.4.4 reverses the order of the two theta terms relative to the
weighted defect \(I^{\mathcal E}-I\). The line defining \(\varphi\) after
(5) on p. 977 prints endoscopic theta minus ordinary theta. The proof
uses ordinary theta minus endoscopic theta as required by the links.

## Comparing the two sequences

Fix the common full lattice \(\Lambda\), the height identifications \(e\)
on the Levi and \(a\) at the bottom, and the coroot family \(r\). Choose
a bottom height change \(T'\) by [`Epsilon.heightChange`](HeightChangeProof.md).
For a trace label \(i\) and \(y\in\Lambda\), the two component identities
and `MeasuredPair.Aligned` give
\[
 \chi_i\big((T_*b^{-1}p)_y\big)
 =\chi_i\big((b^{-1}p)_{e^{-1}y}\big)
 =Y.\mathrm{trace}_{\bot,i}\big(p_{a^{-1}y}\big)
 =Y.\mathrm{trace}_{\bot,i}\big((T'_*p)_y\big).
\]
Here a subscript on a class denotes its compact height component.
`CharacterTower.Represents` and `CharacterTower.Rational` allow
[`twistedThetaSpectrum`](TwistedThetaSpectrumProof.md) to be applied to
the right side (VIII.1.8(1)–(2), p. 952). Hence the left side decreases
rapidly and its Fourier series is the imaginary restriction of a
coroot-rational function.

For \(T_*q\), each \(\chi_i\) belongs to the family in
[`twistedTransferSpectrum`](TwistedTransferSpectrumProof.md) by the
assumed elliptic or projected expansion (VIII.3.6, pp. 965–967).
Its membership in the span of this family gives the same two estimates.
`EndoscopicSpectrum.has_iff` thus gives `HasSpectrum` for each theta
class on \(\pi=\operatorname{range}(\chi)\).

## Returning to the representative

The compact correction has only finitely many nonzero height components.
Its Fourier series is a finite sum of lattice monomials. The difference
clause of [`epsilonSpectrum`](EpsilonSpectrumProof.md) therefore gives
both estimates for \(T_*\epsilon(f)\) on \(\operatorname{span}_{\mathbb C}\pi\)
(VIII.4.4(6)–(7), p. 978).

Put \(g=T.\mathrm{test}(u(f))\). `HeightChange.classOf` identifies its
class with \(T_*\epsilon(f)\). For each form in the span,
`orbitalClassCoefficient` identifies the class coefficients with the
height coefficients of \(g\) for the form pulled back along the compact
quotient map. This transfers both parts of `Good` to \(g\), with the
same rational function. The height change preserves the underlying
function and hence the subgroup of bi-invariance. By `HeightChange.eval`
and the regular clause of `Epsilon.Realizes`, at every common regular
index \(j\) the orbital value is
\[
 W.\mathrm{almost.orbital}_j(g)
   = I^{\mathcal E}(\delta_j,f)-I(\delta_j,f),
 \qquad \delta_j=M.\mathrm{tests.eval}(j).
\]
This is VIII.4.4(1), p. 975, on that locus. Both terms use the same
Levi discriminant normalization and neutral centralizer quotient measure,
with the dual Levi measure line on the mass and the ambient Haar line on
the test.

The printed pages refer to C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2 (2016),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
