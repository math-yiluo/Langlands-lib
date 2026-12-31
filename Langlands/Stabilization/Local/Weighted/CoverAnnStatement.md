# The two covering maps modulo the kernel of induction

`CoverAnnLaws` supplies the quotient map on the right side of the
commutative diagram in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.3.2(2), p. 348. It also gives a splitting,
using the reverse transpose of III.3.1 and both induction identities
of III.3.2, p. 347.

Work in the Haar coordinates of the given source spaces. Suppose the
local test duals for the two indicated filters agree with the subspaces
of distributions carried by finitely many rational unipotent orbits.
Assume the chart and measure compatibility for constant terms, the
regular passage hypotheses, representatives on the Levi, invariant cuts
on finite orbit supports, and the finiteness and location of induced
orbits as in `CoverInductionLaws`. The hypotheses on the unipotent loci
are those of `CoverUnipotentLaws`.

The maps `P` and `R` on these local duals agree with the forward and
reverse transposes on distributions in the chart. The map `R` is a right
inverse to `P`. The annihilators are `orbitalAnn` for the respective
constant terms, as used in `Expansions.rhoJ`. Each map preserves the
corresponding kernel, and the resulting maps on the quotients still
compose to the identity on the original side. This is the assertion on
the distribution factor, independent of the lattice of logarithmic germs.
