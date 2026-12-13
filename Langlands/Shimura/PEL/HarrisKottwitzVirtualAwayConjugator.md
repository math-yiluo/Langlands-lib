# An away frame with the prescribed Frobenius

This module treats the unpolarized comparison away from $p$ in the regular
case of Kottwitz, *Points on some Shimura varieties over finite fields*
(1992), §18, Lemma 18.1, pp. 439–440. It starts with the Tate frame of a
`VirtualReference` for the rational entry $g$ of the triple.

## Conjugacy over the away adeles

At each finite place away from $p$, forgetting the similitude structure in
`HasMatchingAwayComponents` gives conjugacy of units after scalar extension
to an algebraic closure. Cancelling the iterated base change identifies
this extension with that of the local algebra. Conjugacy then descends
by `isConj_of_isConj_tensorProduct` over the infinite local field.

`VirtualAway.isConj_of_adelic` reduces assembly to conjugacy over the full
adeles, where the omitted components agree by construction. The comparison
`divisionTensorAdelesEquiv` changes the base from the rational field to the
centre $K$ and respects projection to every place. In a finite Galois
splitting chart the characteristic polynomial of $g$ is the image of its
separable reduced characteristic polynomial. This gives the regularity
hypothesis for the adelic conjugacy theorem in that chart. Transporting
back and restricting gives `KottwitzTriple.isConj_away`.

`KottwitzTriple.awayConjugator` chooses a unit $w$ with $w g = \gamma w$,
where $\gamma$ denotes the away entry. In `VirtualReference.tate_match`,
precomposing the reference frame with $x \mapsto x w$ preserves the left
algebra action by associativity. The generator identity now identifies
Frobenius with right multiplication by $\gamma$. The entire right action
of the commutant is transported by $b \mapsto w b w^{-1}$. The comparison
here imposes no condition on the alternating pairing.
