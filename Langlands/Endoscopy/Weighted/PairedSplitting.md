# The paired stable splitting coefficient

For a diamond $M\leq A,B\leq L$, [Halleck–Dubé, Lemma 17.18, pp. 180–181](https://arxiv.org/pdf/2611.26750v1#page=180)
compares the stable splitting coefficients under an isogeny of root data.
This module separates the Euclidean determinant and the finite indices in that comparison.

`LeviSpaces.d_map` proves that an isometric linear embedding carrying each flat onto
the corresponding flat preserves every [splitting determinant](LeviSplitting.md).
Indeed it carries the intersections with orthogonal complements to the corresponding
intersections **inside the image**. Applying `GMFamily.RootRestriction.measureFactor_mapSub`
to the three relative spaces gives the assertion even when the determinant vanishes.

## Fixed centers

`CenterPresentation ι X V` specifies increasing relation subgroups $S_H\subset X$ and
a homomorphism $q:X\to V$ with $\ker(q)\cap S_H=S_M$ for each $H$, where $M=\bot$.
The intended $X$ is the cocharacter lattice of the original maximal torus, so also
the character lattice of its complex dual. The relations for the fixed center of
$\widehat H$ consist of the coroots of $H$ and the Galois action differences. In this
application $q$ lands in rational coinvariants modulo the initial Levi directions,
using the paired lattice map to compare both sides in one group. The kernel condition
must be verified on the integral relations. Merely computing the rational spans would
lose finite indices.

Write $Z_H=S_H^\perp\subset\operatorname{Hom}(X,\mathbf C^\times)$ and $R_H=q(S_H)$.
`center_inf` identifies $Z_A\cap Z_B$ with the annihilator of $S_A+S_B$ by evaluating
characters on sums. For $X$ finite free over $\mathbf Z$ and $[R_L:R_A+R_B]$ finite,
`center_index` proves

$$
 [Z_A\cap Z_B:Z_L]=[R_L:R_A+R_B].
$$

The preimage of $R_A+R_B$ in $S_L$ is $S_A+S_B$ by the kernel condition and the modular
law. The equality follows from [annihilator duality](../Nonstandard/AnnihilatorIndex.md).

## Conditional comparison

`PairedSplittingStatement` uses two such presentations and an isometry on the flats.
Assume corresponding image subgroups are commensurable and that for each nonzero
splitting determinant the images for $A$ and $B$ on each side are disjoint and have
sum of finite index in that for $L$. Set

$$
 c_H=[R_{2,H}:R_{1,H}],\qquad
 \delta_i=[R_{i,L}:R_{i,A}+R_{i,B}],\qquad e_i=d_i/\delta_i
$$

with the [relative index](../Nonstandard/LatticeCoefficient.md) for commensurable
subgroups in the definition of $c_H$. The statement is $e_1 c_A c_B=c_L e_2$,
including the zero entries. For a nonzero entry its arithmetic content is
$c_A c_B\delta_2=c_L\delta_1$, obtained by computing both indices relative to the sum
of the two common intersection lattices. This formulation avoids the volume ratio
in (17.3.1). Indeed (17.3.3) and the following finite-index calculation on p. 181 give
$\delta=d\,\nu(M)\nu(L)/(\nu(A)\nu(B))$ for $\nu(H)$ equal to covolume divided by
torsion order. The covolume ratio in (17.3.1) on p. 180 is reversed.

The statement concerns the presented groups. Identifying $c_H$ with the paired
fixed-coroot coefficient, proving the kernel and complementary lattice hypotheses
for a root datum and constructing the isometry from the isogeny are separate steps.
