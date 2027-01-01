# From matrix contraction to rational chambers

`rationalChamber` proves `RationalChamberStatement`. The argument uses the
power test in `LeviCoordinates.matrixChamber` and the rational transporter
assertion of `leviChamber`.

First consider a continuous group automorphism \(f\) with continuous
inverse on a totally disconnected locally compact Hausdorff group.
Suppose \(f^{dk}(x)\to 1\) for every \(x\) and some positive \(d\).
Choose a compact open subgroup \(K\) by van Dantzig's theorem. Define
\[
V=\bigcap_{n\geq 0}f^{-n}(K).
\]
This is a closed subgroup contained in \(K\), and \(f(V)\subseteq V\).
Applying convergence to \(f^j(x)\) for \(0\leq j<d\) shows that all
sufficiently late iterates of \(x\) lie in \(K\). Thus the closed sets
\(f^{-n}(V)\) cover the group. By the Baire theorem one has nonempty
interior. The corresponding iterate is open, so \(V\) contains a
neighborhood of one of its elements and is open.

On the radical, induction identifies the image of the \(dk\)-th
iterate of the adjoint action in each coordinate with conjugation by
the \(k\)-th power of its matrix value. The matrix chamber gives
convergence in each coordinate. The topological embedding gives
convergence in the radical, so the preceding argument gives `Contracts`.
The `LeviModel` identifies the ambient conjugacy equation with the
rational equation for the two images. The rational Levi transporter
then pulls back along the Levi equivalence. These are the two parts
of `Descent.Chamber`.

Finally the Galois descent test at \(\pi\) persists at \(\pi^k\), and
the scale still has norm less than one for \(k>0\). Apply the compact
entry assertion of `matrixChamber` to the scalar extensions of the
compact set. The coordinate images are compact by continuity.
Translation commutes with extension, so eventually each translated
point belongs to the power chamber. In `OnRay` replace the chamber
and use this containment for the translated cosets. Strictness at the
centers and equality of half moduli are unchanged.
