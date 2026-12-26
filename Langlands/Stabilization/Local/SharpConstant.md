# Sharp projection of a transferred constant term

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.4, printed p. 1234, after the globalization proposition,
the intermediate quotient
\(M_\flat=M/Z(G)^\theta\) maps to both \(G_\sharp\) and \(M_\sharp\).
`Related L a b` expresses the common lift condition on their rational
points. It uses a geometric point of the Levi, its image under the
given Levi inclusion, and the two quotients by the fixed centres.
`Lifts` takes the consequences of the two maps of X.7.4 needed here as hypotheses.
Every Levi sharp point has a common lift, and representatives for
\(G_\sharp(F)/\mathrm{im}(G(F))\) can be chosen with common lifts.
`Extends` equates the character values on these pairs.

The field is nonarchimedean of characteristic zero. The inputs include
`DescentLaws` and `Spectral.SharpProjectionStatement`.
Each `System` gives a linear identification of the normalized orbital
quotient with the source of a simultaneous transfer diagram. Transport
the sharp action from that diagram. X.6.1(i), pp. 1220–1221, gives the
average for \(\omega=1\). With a local extension \(\xi\) of \(\omega\)
as in X.6.3, p. 1223, the projection is
\[
 f^\xi=|Q|^{-1}\sum_{q\in Q}\xi(s(q))\,s(q)f,\qquad
 Q=G_\sharp(F)/\mathrm{im}(G(F)).
\]
The diagram uses conjugation by pullback. Its action on the transferred
test has the inverse character, as in `Spectral.SharpProjectionStatement`.
`Aligned` requires that on common strongly regular orbits the ambient
and Levi evaluations transform with a common new representative and
the same scalar. This records the orbital measure compatibility needed
before descending the action to the constant term.

The conclusion used at the separating places of X.7.7, pp. 1238–1239,
is the following. If \(\xi\) extends the Levi character \(\chi\), then
for every elliptic entry \(e\) of the Levi transfer,
\[
 ((f^\xi)_{\tilde M})^e =
 \mathbf 1_{\omega_{\sharp,e}=\chi}\,(f_{\tilde M})^e .
\]
The statement includes equivariance of the constant term for each
common lift. It also gives the formula for the normalized auxiliary
sum of X.3.5 (1), p. 1164, whenever `System.Reads` identifies the
auxiliary evaluations with regular rows of the diagram. In that sum
the coefficient is the transfer factor divided by the rational
component index. `Reads` requires exact equality in the chosen
coordinates. The usual full transfer at that row is `B.N.twistRoot`
times the auxiliary sum, so using that row requires dividing by this
nonzero factor unless it is one.
The lifting assertions and the choice of global
separating places are separate from this local calculation.
