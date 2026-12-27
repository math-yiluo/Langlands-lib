# Lifting an anti-invariant character to a cycle

For the rational class calculation in real simultaneous transfer (Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13), this construction gives a two-term model of the phase character. It uses `KCharacterActions` and `KPhasePairing`.

Suppose $A$ has real coordinates on a character group $B$. A `RealPhase.Presentation` gives a surjection $r:M\to B$ respecting the involutions. Write $N=\ker r$. The geometric complex is restriction
$$
  \operatorname{Hom}(M,\mathbb C^\times)\to\operatorname{Hom}(N,\mathbb C^\times).
$$
Precomposition with $r$ embeds $A$ into the first term. Its image is the kernel of restriction, since a homomorphism trivial on $N$ descends to $B$. The dual complex here uses the inclusion $N\to M$ with the inversion twist of the Weil action on each term. Phase evaluation in opposite degrees satisfies the adjointness identities of `Evaluations`.

For $x$ anti-invariant in $B$ choose $m\in M$ above $x$. Under the twisted action, $x$ is fixed, so
$$
  w\longmapsto m^{-1}w(m)
$$
has values in $N$. It is locally constant since the action factors through the real Galois group. It satisfies the cocycle identity in $N$ by inclusion into $M$. Together with $m$ this gives a cycle of the dual complex. Changing $m$ adds a total boundary by `change_lift`. The evaluation pairing against this cycle restricts on $A$ to the phase character at $x$, by `Presentation.character`.

No freeness of the abelian groups is assumed. The dual complex in this calculation is built from character groups. Using the cycle in a specified transfer factor still requires a comparison with its Weil complex and pairing.
