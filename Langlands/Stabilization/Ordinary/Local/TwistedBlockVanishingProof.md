# Bounded twisted powers above a prime

`Langlands.Stabilization.Ordinary.Local.twistedBlockVanishing` proves
`TwistedBlockVanishingStatement`. This is the vanishing implication in the
block coordinates of Arthur, *A stable trace formula III*, §8, pp. 125–127,
(8.8) and Lemma 8.2.

## Transport of integrality

Fix a finite place $v$ of $E$ and an automorphism $\tau$ over $F$. Pull back
its prime ideal by the restriction of $\tau$ to the integers of $E$, obtaining
$w$. Restriction to the integers of $F$ gives the same prime for $w$ and $v$,
since $\tau$ fixes $F$. For $x\in E$ integral at $w$, write $xd=a$ for
integers $a,d$ of $E$ with $d$ outside the prime of $w$. Then
$\tau(x)\tau(d)=\tau(a)$. The multiplicative valuation of $\tau(d)$ at $v$ is
one, and that of $\tau(a)$ is at most one. Hence $\tau(x)$ is integral at $v$.
The proof uses agreement of the completion valuation with the global valuation
on rational elements. Applying this calculation to all entries of a matrix and
of its inverse transports membership in the compact open integral subgroup.

## All integer powers

`BlockApproximation.boundedPowers_of_integral` takes the subgroup $H$ of
rational matrices integral with integral inverse at **all** primes over the
prime below $v$. The preceding calculation proves that every automorphism over
$F$ preserves $H$. Consequently, in the semidirect product the condition that
the first component belongs to $H$ defines a subgroup. If $g\in H$, every
integer power of $(g,\sigma)$ lies in this subgroup. Localizing the first
component at $v$ gives an element of `FiniteAdelicGL.localIntegral`, which is
compact by `FiniteAdelicGL.isCompact_localIntegral`.

## Application to vanishing

Apply the second assertion of `boundedBlockApproximation`. For a prime outside
$V$ that does not split completely, none of the places over it are in $S$ or
in the allowed set above completely split primes. Thus every integral test tuple
in that assertion satisfies the power condition block by block. The assumed
vanishing applies to each such tuple in the open set, which proves the result.
