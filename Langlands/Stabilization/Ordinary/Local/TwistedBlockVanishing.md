# Vanishing from bounded twisted powers

`Langlands.Stabilization.Ordinary.Local.TwistedBlockVanishingStatement` is the
arithmetic implication of Arthur, *A stable trace formula III*, §8, pp. 125–127,
(8.8) and Lemma 8.2, in the block coordinates used for the case $E\ne F$.

Let $E/F$ be a Galois extension of number fields, $\sigma\in\mathrm{Gal}(E/F)$,
$V$ a finite set of finite places of $F$, and $S$ the set of all places of $E$
over $V$. All infinite places are included separately. In a finite product of
blocks of sizes $n_i$, `LocalBlock S (n i)` takes the product of the general
linear groups over the infinite completions and the completions at $S$.
Let $O$ be an open subset of this product and $e$ a complex function on the
product, continuous on $O$.

For a rational block $g\in\mathrm{GL}_n(E)$ form $(g,\sigma)$ in the semidirect
product for the entrywise action `BlockApproximation.action`. At a finite place
$w$ of $E$, `BlockApproximation.boundedPowers` means that the first components of
$(g,\sigma)^k$, for **all** integers $k$, localized at $w$, lie in some compact
subset of $\mathrm{GL}_n(E_w)$. This checks each coordinate of the powers over a
base place. There are only finitely many places over each base place, finitely
many blocks and finitely many possible automorphism components.

Assume $e$ vanishes at the simultaneous images in $O$ of rational tuples for
which each block satisfies this power condition at every $w$ over a place
outside $V$ that fails to split completely in $E$. Then $e$ vanishes throughout
$O$. The excluded base places for the power condition are exactly the places
in $V$ and those splitting completely, with infinite places already included.

The derivation uses the integral tuples from `BoundedBlockApproximationStatement`.
Integrality of a matrix and its inverse at all places above one base place is
preserved by the Galois action. This gives the power condition in the local
compact integral subgroups. Cyclicity, a generator condition on $\sigma$ and
unramifiedness outside $V$ are unnecessary for this implication. Applying it to
Arthur's function requires the identification of the Levi subset with these
blocks, openness of the regular locus, continuity there and the partial vanishing
(8.8). The statement supplies none of those inputs.
