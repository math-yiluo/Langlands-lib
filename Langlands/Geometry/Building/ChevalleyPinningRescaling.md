# Rescaling the simple-root maps of a pinned Chevalley point

`SplitPinning.scaleSimpleRoots` keeps the split pinning's torus, root datum and
base and multiplies each simple-root vector by its supplied unit. The
normalized root map is the original map precomposed with multiplication by
that unit on the additive line. The proof checks the representing subgroup
and torus-equivariance on all tests and computes the differential on the
epsilon coordinate. If the units constitute a Galois-equivariant family,
semilinearity gives compatibility of the new root vectors. The normalized
root-map compatibility theorem then gives
`GaloisCompatiblePinningData.scaleSimpleRoots`.

`isChevalleyPoint_of_isAdjointTorusTranslation` proves sufficiency in the
translation criterion of Kaletha and Prasad. Take the coordinate family `c`
from `IsAdjointTorusTranslation` and rescale by `a ↦ (c a)⁻¹`. Work first in
the apartment of the split torus over the splitting field with the
unrenormalized prolonged valuation. At the new unit point for a simple root,
the old origin has value `ω((c a)⁻¹)`. Translation adds the real simple-root
value `ω(c a)`, so the sum is zero. Split apartment uniqueness puts both
origins in the same class. The zero tests determine their equality after
translation because the simple roots span the roots. Torus and field
restriction take this equality to the relative apartment, with the original
translation vector modulo the root annihilator.

The source is Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Proposition 6.1.22 and Lemma 6.1.26(1), printed pp. 208–209 (PDF pp. 239–240).
The character-value formula for the valuation of a torus point is in the
1 November 2024 corrections to §2.5(b), p. 24,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
