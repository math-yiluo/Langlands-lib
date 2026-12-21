# Scalar and sign characters for the simple symplectic dual

For each number field, each positive even $n$ and every realization of the
[pinned datum](EvenGLDatum.md), `EvenGLCentresStatement` asks for a
`GlobalData` with `EvenGLCoordinates`. Use the identity projection on
$\Gamma_F$. Both character modules have trivial Galois action. They have
coordinates $e:\mathbb Z\simeq X^*(Z(\widehat G))$ and
$f:\mathbb Z/2\mathbb Z\simeq X^*(Z(\widehat H))$. In the graph
representation $d$ their evaluations satisfy
\[
 e(1)(d(zI_n))=z,\qquad f(1)(d(\epsilon I_n))=\epsilon
 \quad(z\in\mathbb C^\times,\ \epsilon\in\{1,-1\}).
\]
Lean requires the corresponding reconstruction identities for every
central element. The pullback by the twist takes $e(m)$ to $e(-m)$.
There is a coordinate on the split lattice in which the image of $e(m)$
is $m$.

These coordinates come from the scalar centre and its intersection with
the symplectic group. Arthur (1.2.1) p. 9 sends $zI_n$ to $z^{-1}I_n$,
so the connected fixed ambient centre has twist-fixed group $\mu_2$.
The character models provide the arguments of the localization kernels
in Arthur (3.2.4) p. 135, whose ratio in [Global](Global.md) is
$k=|\ker^1(F,Z(\widehat H))|/|\ker^1(F,Z(\widehat G))|$.
The trivial actions in this example are a special case of the actions
considered before (3.2.6) on p. 137.

## Source

- `arthur-2013-endoscopic-classification`, §1.2, printed pp. 9–12, (1.2.1), §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
