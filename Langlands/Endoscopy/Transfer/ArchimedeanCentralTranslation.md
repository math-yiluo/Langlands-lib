# Simultaneous central translation of matching archimedean tests

Let $f,g$ match for a single datum in the sense of
`Transfer.Archimedean.Matches`. For central points $z$ of the source and
$w$ of the auxiliary group, use the forward pullbacks

$$
f_z(x)=f(zx),\qquad g_w(y)=g(wy).
$$

`Central.pull` gives the first test and `translatedAux` the second. The
latter uses `Central.pullAux` on the same space of smooth functions with
inverse kernel character and compact support modulo the kernel.

## Local multiplier

Assume the alignment of the full stabilizer measures under both
translations (`ArchIntegrals.Central.Aligned`). Assume also
`ArchIntegrals.Central.Compatible` for $z,w$ and $a\in\mathbb C^\times$.
This means that translation takes strong rows to strong rows, identifies
the matching loci and multiplies the factor before the discriminant by
$a$ on each matching pair.

`CentralTranslationStatement` gives the equality

$$
SO_\delta(g_w)=a\sum_p \Delta(\delta,p)\,O_p(f_z)
$$

on every strong row for every choice of source and stable representatives.
Here $\Delta$ is `rawFactor`, including the discriminant ratio. In
particular $f_z$ and $a^{-1}g_w$ match for the original factor. The
uncorrected equality keeps the multiplier visible for comparisons across
places.

## A family of translations

For any family $(z_i,w_i,a_i)$ satisfying the hypotheses and containing
$(1,1,1)$, existence of a match for $f$ is equivalent to existence of a
single $g$ such that $f_{z_i}$ and $a_i^{-1}g_{w_i}$ match for every $i$.
The family can, for instance, be indexed by points in a positive split
centre when the corresponding central points and multipliers are supplied.
The assertion is local. It imposes no product formula on the multipliers.
