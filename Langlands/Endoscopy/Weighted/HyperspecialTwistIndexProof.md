# Counting the twists that meet the twisted unit

`hyperspecialTwistIndex` proves `HyperspecialTwistIndexStatement` by
applying `survivingTwists` to the full group of geometric points. This
is the count giving the numerator in Waldspurger's fibre multiplicity,
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153,
as explained in [the statement](HyperspecialTwistIndex.md).

## The two tests for survival

Write $j$ for `twistRationalMap`, $o$ for the origin, $\eta$ for the base
point and $K$ for `unramifiedUnit M`. By `GaloisPoint.extend_injective`
and `GaloisPoint.mem_range_extend_iff_algebraic`, $j$ identifies $G(F)$
with the absolute Galois fixed points. Thus the left multiplier in
`twistSurvives` ranges over exactly the elements $j(g)$ with $g\in G(F)$.

The integral model for the abstract count uses $U=Ko$. Put
$L=\mathcal G(\mathcal O_F)$. We use the equality $L=j^{-1}(K)$ from
`unramifiedUnitLang`. At $a\in Y_\eta$, `transportedTwist`
puts $\xi=a\eta a^{-1}$ in $j(G(F))o$. In Lean this conjugate is
`B.conj a⁻¹ T.base`. Its left coordinate at $o$ is unique, so $\xi\in U$
if and only if $\xi\in j(L)o$, the rational twisted unit `T.unit`.
For Galois fixed $g$ the defect of $ga$ is
$$
  \sigma(ga)^{-1}ga=\sigma(a)^{-1}a.
$$
Hence the comparison applies to every rational left translate of every
representative. The two survival predicates on indices are equal.

## A common quotient at the integral conjugates

Let $N$ be the image of the connected fixed group on geometric points
and $I=Z^\eta N$, with $Z^\eta$ the fixed centre. Both factors stabilize
$\eta$. For $N$ this follows from `IsConnectedFixed.comp_eq` by evaluating
on points and applying `TwistedSpace.mem_centralizer_iff_ad_eq`.
The centre normalizes $N$, so $N$ is normal in $I$. The theorem
`twistCentralLifts` gives finiteness of $C=I/N$ and a central representative for each
class. Replacing one factor by such a representative proves commutativity
in $C$. Write $q:I\to C$ for the quotient map.

Suppose $a\in Y_\eta$ and $\xi=a\eta a^{-1}\in U$. By the unit comparison,
$\xi$ is in `T.unit`. The transport result supplies a tame automorphism
induced by $\xi$ that extends to the model. It identifies the two subgroups
for the new point with $aNa^{-1}$ and $aIa^{-1}$. In `transport_map`, we
precompose $q$ with the inverse of the conjugation isomorphism on $I$.
The resulting surjection has kernel $aNa^{-1}$ and the same codomain $C$
for every $a$. Applying `hyperspecialTwistModel` to this map
produces the required integral model at $\xi$, since $K\xi=Ko$.

Now `survivingTwists` gives finiteness and, at each surviving $t_i$, the
index of $j^{-1}(t_iNt_i^{-1})$ in $j^{-1}(t_iIt_i^{-1})$ as the number of
survivors. Rewriting the survival predicate replaces $U$ by `T.unit` in
both conclusions, including the subtype whose cardinality is taken.
No choice of an initial survivor is needed.
