# An ambient rank bound in compact twisted descent

`UniformCompactDescentStatement` is a variant of
[LaurentCompactDescent](LaurentCompactDescent.md) for a family of
comparisons whose common elliptic indices may vary with the field. It
applies the transfer by labels of [RankUniformTransfer](RankUniformTransfer.md)
to the Lie terms of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §6.3, pp. 171–173, with the correction to (21) in the errata of
3 November 2009, §1, p. 1.

Let $P$ be compact Lie data over a characteristic zero local field. Its
residue characteristic $p$ is also that of the valued overfield. Assume
the character rank of the original datum $D$ is at most $N$. Both
character ranks in every induced pair are then at most $N$. This part
only uses the placements, the coroot data and the rational isogeny.

For the comparison require

$$p>\max(2,\mathrm{eventualBound}(N)), \qquad p\nmid |\Gamma|.$$

For every common index $x$ require `LatticeCompatible` for $\psi_x$ at
$p$. The numerical cutoff is independent of the number of indices, the
sizes of the two character lattice indices and the splitting quotient.
The two local tests on the lattices and the quotient order still apply.
Assume `LaurentAt` at every index, including the local presentations of
both Lie evaluations, the paired measures at integral regular arguments,
the Laurent series model inputs and the integral identity on the two
source diagrams. Also assume the individual weighted facet comparison.

The assertion gives the regular nonstandard equations on all the covers
and the correspondence of the two projected parameters. It gives fixed
center diagrams realizing the corrected ratios and equality of the two
weighted terms at each common index. The barred and epsilon sums agree.
With the standard regular comparison on the contributing rows, the ordinary
value equals the endoscopic regular sum. This is a conditional application
of the equal characteristic identity and single orbit comparison.
