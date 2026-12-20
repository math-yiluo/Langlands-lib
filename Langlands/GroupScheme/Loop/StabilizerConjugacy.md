# Conjugation and equality of stabilizers

In the proof of Lemma 3.5.4, Ngô, *Le lemme fondamental pour les
algèbres de Lie*, p. 45, the vector transported from one centralizer
Lie algebra to another has the same stabilizer as the second reference
vector. This module isolates that equality and the resulting conjugation
of subgroup schemes.

If \(r x=y\) and the stabilizers of these two sections are represented
by \(J\) and \(H\), `stabilizerIso` restricts conjugation by \(r\) to
\(J\cong H\). On each test the stabilizer property supplies the image
of a point and monicity gives uniqueness. Conjugation by the inverse
provides the inverse map. Multiplicativity and naturality can be checked
after the inclusion in the ambient group. `stabilizerIso_spec` gives
the resulting identity in the form `Conjugates`.

For `stabilizer_of_lie`, start instead with commutative stabilizers
\(J\) of \(x\) and \(H\) of \(z\), with \(y=rx\) an element of
\(\operatorname{Lie} H\) in the indicated Lie coordinates. Assume the
chart for \(z\) has the infinitesimal stabilizer property. Commutativity
of \(H\) implies that \(H\) fixes \(y\). Since the stabilizer of \(y\)
is conjugate to that of \(x\), its points commute on every test.
Thus every point fixing \(y\) centralizes \(H\) after arbitrary changes
of test. On the first-order thickening this implies that it fixes the
image of every global element of \(\operatorname{Lie} H\), in particular
\(z\) by the infinitesimal stabilizer property. Hence \(H\) represents
the stabilizer of \(y\) as well.
