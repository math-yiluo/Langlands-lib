# The finite étale trace on compact supports

`EtaleTransfer.compactDescent` supplies the cohomological part of the
finite étale comparison in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.13. Let $h:Y\to X$ be a finite étale surjection
between separated schemes of finite type over a field of positive
characteristic different from $\ell$. Suppose a finite group $\Gamma$
acts by automorphisms over $X$, in the order $\rho_b\circ\rho_a=\rho_{ab}$,
and its graphs cover the fibre product in the sense of
`ProEtale.IsGaloisAction`. Pullback on compact supports is injective and
its image contains all classes fixed by the automorphisms.

The proof works with the condensed $\overline{\mathbf Q}_\ell$ coefficients
of `compactUnit`. On the base, let $u$ be the unit from the coefficient
complex $M$ to $Rh_*Lh^*M$. The two identities from `WeilConjectures` in
`SixFunctors.ProEtale.ModuleObject.Derived.GaloisCoverTrace` give
\[
 t u=|\Gamma|\,1,\qquad u t=\sum_a c_a
\]
for the trace $t$ and the derived Galois actions $c_a$. `traceOnBase`
restricts these morphisms to the full subcategory of bounded
constructible complexes. The identification of $c_a$ with unit transport
uses `derivedUnitTransport_eq_derivedGaloisAction_app`,
`unitTransportHomotopyCompatible` and the module identity
`CondensedRing.galoisAction_eq_unitTransport`.

To see what transport induces, first consider $Z\xrightarrow{g}Y\xrightarrow{h}X$
with both maps proper. Transport inserts the unit of $Lg^*\dashv Rg_*$
inside $Rh_*$ and uses the composition isomorphisms for pushforward and
pullback. `transportComp` verifies this description in the full subcategory,
using the conjugate composition isomorphism for pushforward. Apply
$Ra_{X!}$, where $a_X$ is the structure map. For the constant unit,
`comparison` identifies $Ra_{X!}Rh_*Lh^*\mathbf 1$ with
$Ra_{Y!}\mathbf 1$ by properness, composition of lower shrieks and the
monoidal unit isomorphism. `unitComparison` identifies the resulting map
from $Ra_{X!}\mathbf 1$ with `compactUnitMap`. In `compactTower` the
compatibility of the proper comparison with composition and associativity
of the lower shriek move the inserted unit to $Y$. Naturality and the
composition law for the monoidal units then give `transportComparison`.
Thus $c_a$ induces the proper pullback by $\rho_a$ itself.

`mapTrace` transports the identities through the additive compact support
functor and the comparison isomorphism. `ofTrace` applies the additive
functor to modules given here by inclusion and `gradedHom` in shift $-i$.
The first identity gives injectivity by cancellation of the nonzero
scalar $|\Gamma|$. By the second, a fixed vector $v$ is the pullback of
$|\Gamma|^{-1}t(v)$. This argument allows $\ell$ to divide the group order.
