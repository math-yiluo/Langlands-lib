# Vanishing and degree zero of the homology complex

`Langlands.Ngo.Support.FiberHomologyRangeStatement` is the geometric fibre
calculation for the concentration and degree-zero assertions of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), p. 117, §7.4.1.

Let $g:X\to\operatorname{Spec}K$ be separated of finite type and smooth of
pure relative dimension $d$, where $K$ is separably closed of positive
characteristic different from $\ell$. Put $F=\overline{\mathbf Q}_\ell$ and
$\Lambda_X=g_!F(d)[2d]$. The statement asserts

* $H^{-i}(\Lambda_X)=0$ for every $i<0$.
* If $X$ is connected and has a rational point, the linear map
  $H^0(\Lambda_X)\to F$ given by `fiberTrace` is bijective.

`fiberTrace` composes a representative with the smooth trace, inserts the
zero shift of the unit, and reads the resulting endomorphism through
`shiftedUnitEquiv`. For a connected smooth group the identity supplies the
rational point. Properness is unnecessary. The computation uses smooth
purity and the splitting of complexes on a separably closed point. The
statement concerns individual fibres and does not include gluing over the
base.
