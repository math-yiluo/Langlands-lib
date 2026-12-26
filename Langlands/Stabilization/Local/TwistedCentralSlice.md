# Height cut of the auxiliary integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.10, pp. 215–216, uses a height cutoff and an integral
over the central torus to evaluate auxiliary tests. This statement
derives the two descriptions for the ordinary compact point integral of
vol. 2, VIII.1.9(1), p. 954, with the central averaging convention of
VIII.2.2, pp. 957–958.

Use [the compatible auxiliary tower](TwistedCentral.md) with its
point convergence, height, translation and projection hypotheses.
For an auxiliary test \(u\) at level \(g\), `lift` chooses a compact
upstairs test \(f\) projecting to \(u\). With the same central Haar
measure and character as for test projection, `average` is
\[
 A_g(u,p)=\int_Z {}^c I_M^g(i(z)p,[f])\chi(z)\,dz.
\]
The projection and character relations in `TwistedCentralStatement`
make the average independent of this lift.

For any finitely supported scalar function \(b\) on the upper height
image, `TwistedCentralSliceStatement` gives a compact upstairs test
\(v(x)=b(H_g(x))u(x)\) and the identity
\[
 {}^c I_M^g(p,[v])=b(H_g(j_g(p)))\, A_g(u,p)
\]
for all upper Levi points \(p\). Here \(j_g\) is the twisted Levi
embedding. In particular, taking \(b=1\) on the image heights of a
finite set of points recovers their averaged values from one ordinary
compact test. There is no stability assumption on this ordinary term.
