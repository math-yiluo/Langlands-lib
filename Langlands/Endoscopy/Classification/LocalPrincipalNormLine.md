# Geometric motion from aligned Levi norm charts

`PrincipalCuts.NormLineStatement` gives a sufficient condition for the
geometric input `NormLine` of `MeasuredMotionStatement`. It concerns the
case of a trivial auxiliary projection. The torus maps, chamber comparison
and cocharacter in its hypotheses have to be supplied for each Levi.

Let \(N\) and \(n\) be the ambient and Levi norm data. Assume Galois
stability of the ambient norm relation over rational targets and
`LeviMatching.Forward` for the two inclusions. On the pinned Levi tori
require that membership of a target in the geometric chamber \(Y\) implies
membership of the corresponding source in \(X\). The translated elements
\(z(a),w(a)\) must be paired by the Levi torus map, with \(w(a)\) central
on geometric points. The image of \(z(a)\) under the Levi group embedding
must evaluate a cocharacter defining the twisted Levi in the sense of
`LeviCoordinates.Defines`. This uses the group embedding before the shift
of the twisted origin.

For any base parameter \(t\), each ambient row meeting the target chamber
then has a rational target Levi representative and a geometric source Levi
representative in the specified sets. Their ambient images match and the
ambient source class is Galois invariant. The two ambient images after
translation by \(z(a/t),w(a/t)\) remain regular and match with strongly
regular target wherever a polynomial over the base field does not vanish.
The polynomial may depend on the row and is nonzero at \(t\). This includes
rows whose source class has no rational point.

In Appendix C of *On the cuspidal support of discrete series for p-adic
quasisplit Sp(N) and SO(N)*, arXiv:1504.08364, lines 2702–2738 of
`1504.08364.tex`, B. Xu matches central translates of Levi representatives
and compares character values there using Casselman's formula. The present
criterion adapts that matching of representatives to the geometric part of
the orbital-integral comparison in `MeasuredMotionStatement`.
The Levi torus parametrization in `LeviStrong` supplies representatives.
The generic fixed subgroup calculation in `LeviSeparation` explains the
finite exceptional set. For a matching pair, `NormData.target_regular`
reduces target regularity to strong regularity on the source side.
No transfer-factor identity or realization of packet data is asserted here.
