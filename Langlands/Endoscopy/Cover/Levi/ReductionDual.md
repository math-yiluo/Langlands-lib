# Reverse L-maps for signed reductions

`ReductionDualStatement` states the dual parts of Constructions 5.1.5
and 5.4.5 and of Proposition 5.5.1 for (5.5.1) in T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), pp. 1259–1260, 1267 and 1274. The cocycles and
changes of gauge are those of §3.3 (`kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Write $D,E$ for the data on $S,T$ respectively. Suppose $f:S\to T$ and
$π:R\to A$ satisfy `D.IsReduction E f π`. For a gauge $p$ on $A$ the
source gauge is $p\circ π$. In the sums for the Tits cocycle and the
change of gauge the sign tests are constant on each fiber of $π$, since
$π$ commutes with the Galois action. The sum of the labels on such a fiber
is the pullback of its target label by (5.5.1). Thus the dual map
$\hat f$, modeled by `analyticPull (torusLatticeHom F K f)`, should carry
the target cocycle and gauge cochains exactly to their source counterparts.
The statement includes both identities.

`CoverDatum.IsReductionDual` specifies a family of continuous group
homomorphisms $({}^LT)_p\to({}^LS)_{p\circ π}$ by the rule
$(t,σ)\mapsto(\hat f(t),σ)$ on twisted products. The statement asserts
existence and uniqueness **with this coordinate rule**, and commutation
with the transition maps. `CoverDatum.IsReductionWeil` specifies the
corresponding family on the pullback along $q:W\to\mathrm{Gal}(K/F)$.
It keeps the $W$ component. The statement asserts existence and uniqueness
here too and identifies this family with the pullback of the first one.
This formulation only needs given Tits systems and a continuous group
homomorphism $q$. The construction uses neither local class field theory
nor a separate splitting hypothesis once the systems are supplied.

For the identity reduction the two families are identities. Over the
identity torus morphism, even for different index sets, both are continuous
multiplicative equivalences in corresponding gauges, as the coordinate
maps are identities. Keeping the same index set and taking $π$ to be its
identity gives the common-index construction when the labels pull back.
The statement includes the reduction law for a composite and identifies
both induced maps by their coordinate rules with the composites in reverse
order. This last formulation follows from summing over successive fibers
and contravariance of the dual map.
