# Globalization by powers of the idelic norm

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1253 extend an unramified character at a p-adic place
by taking complex powers of the global norm in coordinates on
\(\widehat U^{\Gamma,0}\). `NormPowerExtension.Statement` gives this
construction as an equivalence for the two-term classes of
`WeilLocalization`, including uniqueness for prescribed powers.

Let \(E/F\) be a finite Galois splitting field, \(p\) a finite place of
\(F\) with a single place \(v\) above it, and \(j\) a local Weil map.
Fix a level description of \(j\) at \(E\) with geometric reciprocity
data \(e\) and conjugating element \(r\), as in `IsLocalRelativeWeilMap`.
Such data exist by `WeilMapSystem.IsLocalWeilMap`. Let \(x\) be a local
class for \(A\xrightarrow{d}B\), with action through the Galois group.
Take a continuous homomorphism
\(\varphi:(\mathbb C^\times)^I\to A\) into the Galois-fixed part of
\(\ker d\). In the application one takes torus coordinates followed
by inclusion. The formulation permits any index type \(I\).

The local condition is that there exist continuous characters
\(\eta_i:E_v^\times\to\mathbb C^\times\), trivial on integral units,
such that for \(y\in W_{E_v}\) mapping to an element \(k\) of the local
splitting kernel,
\[
   \operatorname{character}(x)(k)=
     \varphi\big((\eta_i(e(y)^{-1}))_i\big).
\]
Here \(e(y)\) denotes `reciprocityUnits` and the inverse follows the
normalization of `IsLocalRelativeWeilMap`.

Equivalently, there exist complex exponents \(s_i\) such that the
character \(\psi(a)=\varphi((|a|_{\mathbb A_E}^{s_i})_i)\) on the
idèle class group is trivial on integral units at every finite place
and there is a unique global class localizing to \(x\) with splitting
character \(\psi\circ\texttt{toClasses}\). The tuple `powers` uses
`HeckeCharacter.normPower`. Different choices of exponents can give
the same local values.
