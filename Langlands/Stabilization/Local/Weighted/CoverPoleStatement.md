# Arthur's primitive coefficients under a central cover

In the proof of (1) in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.3.2, p. 347, the first step
compares Arthur's primitive terms. `CoverPoleLaws` gives this step
for compatible geometric rank-one tests. It uses the pole definition
in Arthur, *The local behaviour of weighted orbital integrals*, §3,
printed pp. 236–238, equation (3.2) and the definition preceding
(3.4), as implemented in `ArthurRho`.

The star Levi and opposite radical are \(P,Q\), and their downstairs
counterparts are \(M,N\). `PoleCover` requires \(q(P)\subset M\),
surjectivity on Levi points up to a central factor, \(q(Q)=N\), and
matching elements \(q(u)=w\). These hypotheses concern the geometric
points used for the pole computation. The transverse cocharacter and
representation are compatible with \(q\), the tests use the same
vector space and extremal vector, and the weight and coroot correspond
under the linear map \(j\). For both tests `RegularEquation` assumes
unique solvability of (3.2) in the opposite radical on a punctured
neighborhood of one for each conjugate and radical element.

The conclusion identifies the orbit vector germs for matched inputs,
the entire sets of pole indices, and the scalar `rhoArt`. A pole index
is the nonnegative part of the negative meromorphic order, with the
zero germ assigned index zero. The supremum is divided by the extremal
weight evaluated on the coroot. There is no Haar factor. This result
compares the tests once chosen and does not construct the geometric
cover or the representation.
