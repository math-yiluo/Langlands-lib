# Exactness of smooth coinvariants for a directed compact cover

Let $G$ be a group with a topology and $U,M\le G$ with $M$ normalizing
$U$. For a commutative ring $R$, `Jacquet.smoothCoinvariantsFunctor` sends
a smooth $R$-representation $V$ of $G$ to
\[
 V_U=V/\langle uv-v\mid u\in U,\ v\in V\rangle_R
\]
with the induced action of $M$ in its subspace topology. This is the
unnormalized functor. Its carrier is `Jacquet.Coinvariants`, and it acts
on arrows by `Jacquet.map` (`smoothCoinvariantsFunctor_map_hom`).
Smoothness follows from `isSmooth_action`. The functor laws are `map_id`
and `map_comp` on the underlying intertwiners.

## Exactness

Assume now that $G$ is a topological group, the coefficients form a field
$k$, and `IsAveragingCover k U K` holds. Thus $U$ is the union of the
family $K_j$, directed by inclusion, of compact subgroups of invertible
pro-order in $k$. A finite continuous quotient of each $K_j$ with the
discrete topology has order a unit in $k$.

`smoothCoinvariantsFunctor_preservesShortExact` proves
`SmoothRep.PreservesShortExact` for this functor. The underlying theorem
`map_shortExact_of_isAveragingCover` allows the three modules to lie in
independent universes. For intertwiners $V\xrightarrow{i} W\xrightarrow{q} X$
with $i$ injective, $q$ surjective and $\operatorname{im} i=\ker q$, it
proves the same three assertions for $i_U,q_U$. Only $W$ needs a smoothness
hypothesis, since smoothness descends to quotients and passes to submodules.

## Proof

For any intertwiner $f$ between smooth representations,
`map_eq_zero_iff_exists_mk_of_isAveragingCover` shows that each class in
$\ker f_U$ has a representative in $\ker f$. Write the class as $[v]$.
Since $[f(v)]=0$, `mk_eq_zero_iff_exists_normalizedAverage` gives a $K_j$
whose normalized average kills $f(v)$. Average $v$ over the same subgroup.
By `Compact.normalizedAverage_natural`, the resulting vector lies in
$\ker f$. By `mk_normalizedAverage_of_le` it still represents $[v]$,
since $K_j\le U$. The reverse implication follows from $f_U[v]=[f(v)]$.

* For injective $i$, a class in $\ker i_U$ therefore has representative
  zero (`map_injective_of_isAveragingCover`).
* If $\operatorname{im} i=\ker q$ and $W,X$ are smooth, the classes in
  $\ker q_U$ are precisely those represented by $i(v)$, hence are exactly
  $\operatorname{im} i_U$ (`map_range_eq_ker_of_isAveragingCover`).
* For surjective $q$, lifting a representative of any target class proves
  `map_surjective_of_surjective` over a commutative ring without topology
  or averaging hypotheses.

## Source and scope

M.-F. Vignéras, *Représentations ℓ-modulaires d'un groupe réductif p-adique
avec ℓ ≠ p* (1996), I.4.10(a,b) and the preceding definition, printed
p. 34 (PDF p. 52), gives the averaging criterion and exactness for a
locally profinite group exhausted by an increasing sequence of compact
open subgroups of invertible pro-order. The argument above derives the
directed version for the ambient group and the normalizer action. It
uses neither openness of $K_j$ in $G$ nor normality of $K_j$ in $U$.
