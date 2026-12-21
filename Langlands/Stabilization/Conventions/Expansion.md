# Weights and transferred terms in one geometric part

Arthur's *A stable trace formula I. General expansions*, §7, (7.1)–(7.4),
pp. 92–95 of the registered preprint (`arthur-stable-trace-formula-I`),
uses the same proper endoscopic weights for the orbital coefficients
and for the admissible elliptic coefficients. Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* II, VI.5.2, p. 694
and VI.5.4, p. 696 (`moeglin-waldspurger-2016-twisted-stabilization-2`),
write the corresponding operation on distributions as a sum of transfers.
The two definitions in this module express the comparison on the
[geometric coefficient families](../Geometric/CoefficientFamilies.md).

`withEllipticWeights C q` replaces the rational weight of each proper
elliptic representative $e$ by $q(e)$. The auxiliary extension, test
space, transfer map, bases, invariant coefficients and lower stable
coefficients are unchanged. In particular no choice of preimage is
made when several stable indices transfer to one basis element.

Fix a geometric range $k$, a part $p$ and auxiliary tests $g_e$.
For $x=((e,d),\delta)$ in the fibre of $p$, let $c_x$ be the lower
coefficient at $(e,d)$ and $S_{e,d}$ the stable basis distribution of
the auxiliary group. Then `transferredPart C q k p g` is

$$
  \sum_{x\in\operatorname{supp}(C.\mathrm{lowerFibre}(k,p))}
       c_x\,q(e)\,S_{e,d}(g_e).
$$

The fibre condition says that the transfer of $d$ has image $\delta$
in this part. Irrelevant pairs have no image. The support is finite
by `CoefficientFamilies.finite`. The rational weights act through their
images in $\mathbb C$. See the [specialization statement](ExpansionStatement.md)
for the comparison with the proper distribution on the original test space.
