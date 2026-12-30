# Auxiliary tests and germs of real geometric distributions

`AuxiliaryGermExtensionStatement` isolates the evaluation on auxiliary tests
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.1.10, pp. 213–215, used in V.2.1, pp. 491–492 and 496–497. The
construction on p. 213 cuts a test down to compact support with a height
cutoff. Here the real version uses any compact smooth representative of the
same germs near finitely many conjugacy classes. The Endoscopy regular orbital theorem
`Transfer.Archimedean.OrbitalStatement` enters in the compact invariant
quotient upstairs.

Consider a real auxiliary extension $J\to H$ with central inclusion $i$ and
stable data $S$. Use the upstairs measures in $S$ and trivial character for
compact orbital integrals. The auxiliary tests $g$ in `ArchIntegrals.aux` have
compact projected support and satisfy
$g(i(c)y)=S.\chi(c)^{-1}g(y)$, with $S.\chi=\lambda_\natural$. Equip them
with the locally convex inductive limit topology over compact supports
downstairs. On each fixed stage one uses uniform convergence on upstairs
compact sets of every word of Lie derivatives, including the empty word.

For every finite union $O$ of twisted rational conjugacy classes upstairs,
there exists a compact test $f$ agreeing with $g$ on a neighborhood of each
point in $O$. There is a unique linear map $P$ from `realGeom` upstairs to
the continuous dual of these auxiliary tests such that
$$P(\delta)(g)=\delta([f])$$
whenever $\delta$ is supported on $O$ and $f$ agrees with $g$ in this sense.
Here $[f]$ denotes the compact invariant quotient class. Agreement of germs
preserves all transverse derivatives. There is no measure factor in this
local evaluation. The statement concerns raw auxiliary tests and leaves
factorization through orbital quotients separate.
