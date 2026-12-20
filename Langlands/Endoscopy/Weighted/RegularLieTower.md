# Centralizer normalization on the graph of regular parameters

The matching of centralizer measures in Halleck-Dubé, Remark 17.7
(p. 173), allows a common change of scale. A comparison across fields
benefits from a measure chosen on each side independently. The reference here
is the reduction normalization of Waldspurger, *Endoscopie et changement de
caractéristique*, §§2.2–2.3 and Lemma 3.1.1 (1). The result below is a
deduction for the stable recursions used in `PairedStableNormalization`.

For a regular parameter $b$, `RegularLieTower b` chooses a representative
$X$ over the separable closure, an affine torus $T$ and a character
identification $e$ satisfying `ToralChart` for $X$. It gives a stable
recursion `sums` with $T(F)$ identified with the stabilizers at every
node and rational class, and singles out a node `root`. These are inputs.
The chart condition concerns the Galois action and the point. It does
not ensure that the integrands in the recursion represent the desired
test function or orbits for $b$. Such geometric identifications are
needed separately in applications.

`Value dt z` means the vector computed with the torus measure $dt$ takes
the value $z$ at `root`. `IsReductionValue z` requires such an evaluation
with Haar measure giving the positive subgroup mass
$q^{-\dim(X^*(T)_{\mathbb Q}^{I_F})/2}$. The function `reductionValue`
selects a scalar satisfying this predicate when one exists.

Let $M$ be a nonstandard Levi pair for the common action and let $j$
identify the regular parameter spaces by the given toral transport.
Use a family of these towers on each side. For corresponding
parameters $b,jb$, `MatchedValues` requires a Weyl element of the
second Levi carrying the transported first representative to the
second. Precompose the second character identification with that
element. The two evaluations must use Haar measures paired in these
aligned coordinates. The ambient measures and measures for Arthur's
weights in the towers stay fixed.

Assume `GoodPrime` at the residue characteristic, the units for toral
transport over the separable closure, and invertibility there of the
first Weyl group order. `RegularLieNormalizationStatement` says that
the reduction value on each side exists and is unique. Write these
values as $S_0(b),T_0(jb)$. They match, and the full set of matching
evaluations at the pair is
$$
  \{(a^{-1} S_0(b),a^{-1} T_0(jb)) \mid a\in\mathbb R,\ a>0\}.
$$
Consequently for any pointwise matching $S,T$, the identity
$S(b)=c(M)T(jb)$ on all regular parameters holds exactly when it holds
for $S_0,T_0$, with the same fixed-lattice coefficient
`ρ.coefficient M`. The scale may vary with $b$. The assertion compares
normalizations in one field and leaves comparison of the reduction
values across fields to a separate argument.
