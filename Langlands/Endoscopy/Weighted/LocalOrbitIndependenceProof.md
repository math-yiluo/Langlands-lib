# Independence of the local class sum

`Langlands.Endoscopy.Weighted.localOrbitIndependence` proves
[`LocalOrbitIndependenceStatement`](LocalOrbit.md). Fix a nonarchimedean local
field $F$, an embedding $i\colon M\to G$, a rational Levi vector $x$, an integral
model $B$ of $G$, a linear map $p$ into a finite dimensional real space $V$ and an
additive Haar measure $dv$ on $V$. Take two choices of Levi transporters $O,O'$
for $x$, two complete families $D,E$ of local parabolics, and measures $m$ on the
data `O.data D p dv` and $m'$ on `O'.data E p dv`, both with the standard
normalization `LieSumData.Measures.Standard`. Then for every class function $w$
on `LeviClasses x` the two class sums agree. The proof compares the two sums
class by class; the hypothesis that $G$ is connected reductive is not used.

Write $X_c$ and $X'_c$ for the points of class $c$ in the Lie algebra of $G$
given by $O$ and $O'$, $J_c$ and $J'_c$ for their stabilizers in $G(F)$, and
$\nu_c$, $\nu'_c$ for the quotient measures of $m$ and $m'$. The term of class $c$
is $w(c)$ times the normalized weighted integral `weightedLieIntegral` of the
lattice unit `unitTest (RationalLie.lattice B)`, with hull volumes of the vertices
of $D$ (respectively $E$).

## Conjugation of stabilizers

`stabilizerConj` turns the bijection `MulAction.stabilizerEquivStabilizer`
between the stabilizers of $x$ and of $y=r x$ into an isomorphism of topological
groups: in both directions the underlying map is $a\mapsto r a r^{-1}$ (or
$a\mapsto r^{-1}a r$) on the subtype, which is continuous in the subspace
topology. `stabilizerConj_apply` records $\varphi(a)=r a r^{-1}$.

## Transport of the standard normalization

`measurePreserving_of_largestCompact` states: let $e\colon S\to T$ be an
isomorphism of topological groups with $T$ locally compact, second countable and
Hausdorff, and let $\mu$, $\nu$ be Haar measures on $S$ and $T$ that give mass one
to a largest compact subgroup $H\subseteq S$, respectively $K\subseteq T$. Then
$e$ carries $\mu$ to $\nu$.

Since $e$ and $e^{-1}$ preserve compactness, the preimage of $K$ is a compact
subgroup of $S$, hence contained in $H$, and the image of $H$ is a compact subgroup
of $T$, hence contained in $K$; so $e^{-1}(K)=H$. By uniqueness of Haar measure
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`) the pushforward of $\mu$ is
$c\,\nu$ with $c$ = `haarScalarFactor`. Evaluating on $K$ gives
$1=\mu(H)=c\,\nu(K)=c$.

## Comparison for one change of representative

`weightedLieIntegral_eq_of_largestCompact` is a variant of
[`lieClassChange`](LieClassChangeProof.md) adapted to the standard normalization.
Let $G$ be a locally compact, second countable, Hausdorff topological group with
its Borel $\sigma$-algebra acting on a Lie algebra $L$, let $y=r x$ with $r\in G$
and $y=e(x)$ for a Lie algebra automorphism $e$, and let the stabilizer $G_y$ be
closed. Fix a left invariant measure $dg$ on $G$, right invariant Haar measures
$dt$ on $G_x$ and $dt'$ on $G_y$ each giving mass one to a largest compact
subgroup, and quotient measures $\nu$, $\nu'$ compatible with $(dg,dt)$ and
$(dg,dt')$ in the sense of `IsCompatible`. If the vertex families $Y$ and $Y'$
satisfy
$$
 v_\mu\big(Y'([r g])\big)=v_\mu\big(Y([g])\big)\qquad(g\in G)
$$
for the hull volume $v_\mu$ = `arthurWeight`, then the two normalized weighted
integrals of any test $f$ agree.

The proof proceeds as follows.

1. $G_y$ is closed, so it is locally compact, and it is second countable as a
   subspace. By the previous section, conjugation by $r$ (`stabilizerConj`)
   carries $dt$ to $dt'$.
2. `Langlands.QuotientIntegration.conjugateMeasure` (the proof of
   [`ConjugateMeasureStatement`](../../Analysis/Local/QuotientConjugate.md))
   then gives a measurable equivalence $q$ with $q[g]=[r g]$ which carries $\nu$
   to every compatible measure on $G_y\backslash G$, in particular to $\nu'$.
3. The square-root discriminant factors agree because
   `lieDiscriminant_lieEquiv` gives $D(e x)=D(x)$.
4. Changing variables along $q$ (`MeasureTheory.MeasurePreserving.integral_comp'`)
   reduces the claim to equality of the integrands at $[g]$ and $q[g]=[r g]$. The
   hull volumes agree by hypothesis, and the orbit values agree by
   `orbitFunction_change`, since $(r g)^{-1}y=g^{-1}x$.

No integrability is needed: the integrands correspond under $q$.

## Change of chart and of representative in the vertices

The remaining declarations use on $G(F)$ the topology `rationalPointTopology`,
the topological group and local compactness results
`rationalPoint_isTopologicalGroup` and `rationalPoint_locallyCompactSpace`, and
the Borel $\sigma$-algebra, as `RationalLie.ofModel` does.

`LocalOrbit.weight_change` states that for $n\in M(F)$, the hull volume of the
vertices of $(O',E)$ at $[i(n)g]$ equals that of the vertices of $(O,D)$ at $[g]$.
By `LocalOrbit.weight` both sides are hull volumes of the Iwasawa vertex families
`E.vertex p (i(n) g)` and `D.vertex p g`. By `LocalParabolics.vertex_mul` the
first family is the translate of `E.vertex p g` by $p(-H_M(n))$, and translation
does not change the volume (`arthurWeight_add_const`). Finally
`LocalParabolics.range_vertex` shows that the vertex families of $D$ and $E$ at
$g$ have the same set of values, so their convex hulls and hence their volumes
coincide.

## The class terms and the sum

`LocalOrbit.term_eq` proves equality of the integrals of class $c$. By
`LocalOrbit.point_change` there is $n\in M(F)$ with $i(n)\cdot X_c=X'_c$. The
comparison of the previous sections is applied to $G(F)$ acting on its rational
Lie algebra with $r=i(n)$ and $e$ = `RationalLie.conjugation` $(i(n))$. The
remaining inputs are:

- closedness of $J'_c$ (`LocalOrbit.closed`);
- the ambient measure `RationalLie.groupHaar B`, which both data use;
- second countability and the Hausdorff property of $G(F)$
  (`rationalPoint_secondCountableTopology`, `rationalPoint_t2Space`);
- the standard normalization of $m$ and $m'$ at $c$ and their compatibility;
- `LocalOrbit.weight_change` for the hull volumes.

The test function is the lattice unit in both sums.

`LocalOrbit.value_eq` writes `LieSumData.value` (through `lieClassSum`) as the
sum over `LeviClasses x`, and `LocalOrbit.value_change` adds the equalities of
`term_eq` over the classes; the two finite sums use the same index set.

In Lean, `term_eq` is stated for the terms as they occur in the two
`LieSumData` structures, but the comparison lemma is applied with the group
`rationalPoints G` and the Lie algebra `RationalLie.Space G` themselves. Each
side is then identified with a component of one structure by unfolding
definitions. A direct identification of components of `O.data D p dv` with
those of `O'.data E p dv` makes the kernel unfold both structures, which does
not terminate in practice.
