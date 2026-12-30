# Comparing integrability on central quotients

The tempered assertion after (2) in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, p. 328 uses restriction along the inner twisting fibre. `CentralLpStatement` isolates the change of domain for the absolute matrix coefficients occurring in the \(L^{2+\epsilon}\) test.

Let \(G,H\) be second countable locally compact Hausdorff groups, with Borel measurable structures on their central quotients. Use a `TwistExtension` \(G\xrightarrow i H\xrightarrow q D\) into a group with commutative quotient, satisfying `Untwists` as in III.2.3. Suppose that \(D/q(Z(H))\) is finite and that the twisting automorphism \(\theta\) of \(G\) fixes its centre pointwise.

The map \(i\) induces an open embedding \(b:G/Z(G)\to H/Z(H)\) of groups. Finitely many left translates of its range by classes of elements of \(H\) cover \(H/Z(H)\). For any Haar measures \(\mu,\nu\) on the two central quotients, any real function \(f\) on \(H/Z(H)\), and any extended nonnegative exponent \(p\),
\[
  f\in L^p(\nu)\quad\Longleftrightarrow\quad
  \forall t\in H,\quad [x\mapsto f([t]b(x))]\in L^p(\mu).
\]
Membership means `MeasureTheory.MemLp`, including its almost everywhere strong measurability condition. The criterion is independent of the relative scaling of the Haar measures.
