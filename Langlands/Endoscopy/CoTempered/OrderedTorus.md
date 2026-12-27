# Comparing opposite inductions over the character group

`Langlands.Endoscopy.CoTempered.OrderedTorusStatement` derives
`OrderedOppositeFlat.Along` from `OrderedTorus.Tests`, assuming
`OrderedTwistsStatement` and `OrderedOppositeFlatStatement`. It is an
internal variant of the deformation step in the proof of AGIKMS
Proposition B.3.2, using the full unramified character group of the
reversed rational Levi.

Fix a rational realization of a locally compact nonarchimedean group
over a nonarchimedean local field and an opposite parabolic datum with
opposite subgroup \(\bar P\) and Levi \(M\). Let \(A,B\) be smooth
representations of \(M\) with \(A\) irreducible and admissible. Fix
equivalences from \(X,Y\) to their respective normalized opposite
inductions. The test for two morphisms \(f,k:X\to Y\) uses one compact
open subgroup \(U\) with \(G=\bar P U\) and one function \(w\) on the
parameter group fixing the identity. For each morphism it requires a
family of intertwiners
\[
  i_{\bar P}^G(\chi_M\otimes A)\longrightarrow
  i_{\bar P}^G(w(\chi)_M\otimes B).
\]
At the trivial character the restrictions of the outputs to \(U\)
must agree with the given morphism in the chosen coordinates. On each
input family with constant restriction to \(U\), every output evaluation
at a point of \(U\), followed by a linear functional on the inducing
space of \(B\), must be continuous at the trivial character.

The conclusion gives simultaneous families indexed by complex numbers,
with the intersection actions fixed, the same two values at zero, weak
continuity there on flat inputs, and irreducible source inductions
frequently in the punctured neighborhoods of zero. The character
parameter can be chosen using a sequence from the dense irreducible
locus. No regularity of this choice away from zero is required. This
criterion assumes the two operator families and does not assert
irreducibility on a prescribed analytic curve.
