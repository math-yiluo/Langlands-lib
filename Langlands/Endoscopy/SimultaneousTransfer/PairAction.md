# Restriction followed by an automorphism of a Levi pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2 p. 59, I.3.4 p. 63 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
use invariance under automorphisms of the pair to remove dependence
on the identification of a relevant Levi. This module proves a
conditional row comparison for one such change of identification.

## Convention and hypotheses

In `LeviMatching.PairAction`, $k$ is the permutation on source Levi
points induced by $x\mapsto gxg^{-1}$ in the ambient space. This uses
`TwistedSpace.conj` with argument $g^{-1}$. Let $p,q$ be paired lifts
for the endoscopic Levi via a chart isomorphism, and let $w(p,q)$ be
the multiplier on stable tests. If $q$ is a common row in the sense of
[RegularDetection](RegularDetection.md), $p$ must also be common, and
$k$ must identify the Levi matching loci. The predicate `Moves` relates
matching pairs $(p,x)$ and $(q,kx)$ above paired lifts.

The hypothesis on Levi bifactors is that moving both arguments
multiplies the bifactor by $w(p,q)/w(r,z)$ for the respective pairs of
lifts $p,q$ and $r,z$. When any moves exist the absolute normalization
at **one** move must satisfy

$$
 \Delta_M(q,kx)=w(p,q)\,\omega(g)^{-1}\Delta_M(p,x).
$$

The inverse here is a separate hypothesis. I.3.2 p. 59 prints
$\omega(g)$ in the choice of transported factor before any subsequent
change of auxiliary data. With I.2.1 p. 28, replacing $g$ by $gm$ for
$m\in M(F)$ multiplies the left side by $\omega(m)^{-1}$, since the
new conjugator in the image Levi is $gmg^{-1}$. The printed multiplier
would change by $\omega(m)$. Also the orbital integral of I.2.4 p. 34
acquires $\omega(g)$ at $gxg^{-1}$, as in the action of I.3.1 p. 57.
The inverse in the hypothesis cancels this character. The two choices
agree for characters of order dividing two. The derivation here leaves
the choice of normalized data and its verification explicit.

## Proof

`PairAction.factor` divides by the factor at the specified move and
uses the bifactor identity. The character of $g$ cancels in this ratio.
By `Compatible.agree` of [LeviMatching](LeviMatching.md) one can
replace both Levi factors by ambient ones. The ambient character law
then removes the conjugation by $g$ and its inverse character at once.

`PairAction.ambient` proves the resulting identity at **every** ambient
source point $y$, with both factors extended by zero. If $y$ matches
the first ambient row, rational orbit descent gives a conjugate Levi
point $x$. If it matches the second, one first obtains a Levi point
$kx$ and composes the conjugator with $g^{-1}$ in the right action.
In both cases the two ambient factors transform by the same character
under the remaining conjugation. If neither row matches, both vanish.

Thus the ambient loci agree and the nonzero scalar $w(p,q)$ relates
their coefficient vectors for the consistent transversals of
[TransitionRows](TransitionRows.md). Their supports agree as well.
`PairAction.restricts` applies `Compatible.sourceRow` at $q$ and
uses this scalar to rewrite the source comparison at $p$. On the
stable side, evaluation of the automorphism at $q$ gives $w(p,q)$
times evaluation at $p$, where stable restriction applies. This proves
`Matching.Restricts` for the composite. The separating set is the
intersection of the common rows with the dense open interior of the
second projection of the pairing relation. The proof assumes the
individual constant term formulas, the stable evaluation law for the
automorphism, and the measure, orbit, local constancy and density
hypotheses displayed in `PairAction.restricts`.
