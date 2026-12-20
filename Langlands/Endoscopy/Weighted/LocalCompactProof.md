# Compact normalization of paired stable Lie families

`localCompact` proves [LocalCompactStatement](LocalCompact.md). Fix regular
parameters $b,c$ and centralizer charts with tori $T,U$. Assume `GoodPrime`
for the residue characteristic. From [PairedAt](PairedLocal.md) the proof
uses exactly the matched measures (`PairedHaar`) and the two witnesses
(`Uses`) that these measures induce all the stabilizer measures. The
comparison holds for every complex coefficient $C$.

## The standard systems

`StableLieFamily.standardize` applies
[LocalLieFamily.standardize](LocalOrbitStandardProof.md) in each row.
It keeps the induced diagram, the local groups and the orbits. At every
regular parameter it gives the largest compact subgroup of each stabilizer
mass one. The measure on the left quotient changes with the stabilizer
measure according to the quotient integral formula.

At $b$, `standardize_standard` evaluates the normalization in each row
at the restriction of $b$ to that row. By `LocalLieFamily.existsUnique_standard`,
any other standard system agrees there on both the stabilizer and quotient
measures. Function extensionality gives `StableLieFamily.existsUnique_standard`
for the whole system at $b$. The same argument applies at $c$. Moreover,
`standardize_unramified` preserves the unramified hypothesis since rowwise
integrality persists and the quasi-split groups are unchanged.

## The compact indices

`pairedHaar_compatible` extracts the morphism realizing $n\psi^*$ from
`PairedHaar`. The residue prime is coprime to $n$, so $n$ is nonzero.
Thus [compatibleTori_of_multiple](PairedLocalMass.md) gives Galois
equivariance of the rational pullback in the two charts.

`StableLieFamily.asTower` chooses the stabilizer identifications from
`Uses` in each row. The ambient rational points are Hausdorff, their Haar
measure is regular, and reductivity gives trivial modular character and
hence right invariance. These are the three properties supplied by
`allMeasures`. The chosen identifications induce the original measures,
so `asTower_evaluates` recovers the original vector of stable values.

`pairedAt_standard_iff` applies
[TorusLieTower.paired_standard_iff](CompactLieMeasureProof.md) to the two
towers at their full rows. To see the direction of the ratio, write
$K_T,K_U$ for the rational common norm kernels, $T^+,U^+$ for the positive
subgroups, and put
$$
 a=[K_T:T^+],\qquad d=[K_U:U^+].
$$
The tower comparison passes to reduction measures with a common positive
mass $w$ on the positive subgroups. The two compact masses are then $aw$
and $dw$. The quotient measures scale inversely throughout the stable
recursion. Writing $S_T^1,S_U^1$ for the full values of any two standard
systems gives
$$
 L.\mathrm{stable}(b)=C\,N.\mathrm{stable}(c)
 \quad\Longleftrightarrow\quad (aw)^{-1}S_T^1=C(dw)^{-1}S_U^1
 \quad\Longleftrightarrow\quad S_T^1=C\,\frac{a}{d}\,S_U^1.
$$
Only positive masses and indices are cancelled. In particular the formula
also holds when $C$ or either stable value vanishes. Taking the measures
of the two standardized families gives `pairedAt_standardize_iff`.
