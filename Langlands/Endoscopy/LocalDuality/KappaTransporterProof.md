# The κ-weight of the inverse transporter

`Langlands.Endoscopy.LocalDuality.kappaTransporter` proves
[`KappaTransporterStatement`](KappaTransporter.md). Apply
[`KappaCharacterStatement`](KappaCharacter.md) to `TorusDualityStatement`
and the equivariant cocharacter chart. For the fixed parameter $\kappa$,
this gives a unique character $\chi$ satisfying `IsKappaCharacter`.
Any character satisfying the strengthened conclusion already satisfies
that predicate, so it suffices to verify the transporter rule for $\chi$.

Let $x$ be the fixed base point, $e$ the equivariant identification of
its stabilizer with $T(K)$, and $j$ the given locally constant cocycle.
Write $a_\sigma$ for the element of $B$ underlying $e^{-1}(j_\sigma)$.
Since the Galois action respects inverses, the descent equation
$g^{-1}a_\sigma\sigma(g)=1$ gives
$$
  \sigma(g^{-1})=g^{-1}a_\sigma.
$$
The proof uses this equality twice. First, $a_\sigma$ stabilizes $x$, so
$$
  \sigma(g^{-1}\cdot x)=(g^{-1}a_\sigma)\cdot x=g^{-1}\cdot x.
$$
This makes $b=g^{-1}$ a transporter. Second, the left-action convention
of [`transporterCocycle`](../StableOrbit.md) gives
$$
  b^{-1}\sigma(b)=(g^{-1})^{-1}(g^{-1}a_\sigma)=a_\sigma.
$$
Applying $e$ therefore recovers $j_\sigma$ for every $\sigma$.

Lean proves equality of the cocycles by function and subtype
extensionality, comparing their values after applying $e^{-1}$.
Passing to the quotient and using `Subtype.ext` for the locally constant
classes shows that [`mapContinuousH1`](AbelianH1.md) sends
[`invariant`](../StableOrbit/Orbital.md) to `lcClass j hj`.
Unfolding `orbitWeight` now gives $\chi([j])$ viewed in $\mathbb C$.

This sign agrees with the weight in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, (1.6.3) and Definition 1.7.1, pp. 15–16. The equation
in §8.2, p. 145, motivates the choice of inverse transporter. There it
involves Frobenius on loop points. The proof here assumes the equation
for every $\sigma\in\operatorname{Gal}(K/F)$.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
