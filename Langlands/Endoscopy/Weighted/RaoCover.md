# A finite cover of the moving quotient from unipotent and height data

`RaoCoverStatement` gives a sufficient condition for the [finite cover of a
moving orbit](RadicalFiber.md) used in the local deformation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. The reduction combines the adjacent parabolic argument
of Arthur, *The local behaviour of weighted orbital integrals*, §3,
pp. 236–240, with the unipotent measure and the change of variables in
§§5–6, pp. 245–251. It is a derived conditional statement. This file
neither proves it nor constructs the group and representation data for
any particular endoscopic datum.

## The quotient and the conclusion

Work over a nonarchimedean local field of characteristic zero. Take a
[parabolic motion](ParabolicMass.md) $Q$ for twisted spaces $X,Y$ with
ambient group $G$ and Levi group $M$. Both spaces are Hausdorff. The
groups are locally compact Hausdorff and second countable, with their
Borel measurable spaces. Use the [parabolic measures](ParabolicComparison.md),
with right invariant Levi Haar measure. Write $A,H$ for the specified
stabilizers in $M,G$, $U$ for the radical and $K$ for the compact group.
Let $P$ be a moving orbit for $H$. Suppose the positions avoiding $S$ are
dense in the split torus and, near one in those positions, $P.p$ equals
the image of $Q.p$ in $X$. Require the character of $P$ to be locally
constant, unitary and trivial on $U$, and the test to be locally constant
and compactly supported.

Assume `RaoGeometry` below. For $A_0\le H$, take an orbit measure $ν$ for
$A_0$ with the same ambient Haar measure as $Q$. Require
[`Components`](DensityComponents.md) for $ν$ and $Q.D.r$, including the
counting measure convention on the finite space $A_0\backslash H$.
Then the measure on $A_0\backslash G$ is a finite sum of measures, each
admitting `MovingOrbit.Piece` for `P.restrict le`. The restriction keeps
the point, scalar, character, test and weight. A piece includes the
measure identity, the formula for the pulled back test, the polynomial
vector realization, the denominator and bound conditions, and the
correction of the weight. Disjointness of supports is unnecessary.

## Geometric inputs

* Use a [radical orbit](RadicalTerms.md) $R$ with topological rational
  point group and shift $a$ continuous at one. A closed group embedding
  $j:R.G(F)\to G$ carries the radical onto $U$. Its image centralizes
  the image in $X$ of a point $o\in Y$.
* Identify $M$ topologically with $G_0(F)$ for a smooth affine group
  scheme over the field. Take the [cocharacter and Lie data](RaoDomain.md)
  on $G_0$, including the invariant nondegenerate symmetric form, the
  triple or zero case, and injective coordinates onto the weights at
  least two. Let $p_0$ be a Lie exponential of $X_0$, $y_0=o p_0$ under
  this identification, and require $A$ to be the full stabilizer of $y_0$.
  A morphism $G_0\to R.G$ realizes the Levi inclusion after applying $j$,
  takes rational points into the Levi of $R$ and commutes there with all
  shifts. The rational dynamic parabolic times a compact subgroup $L$
  with Haar measure covers $M$. The image of $L$ lies in $K$ and
  normalizes $U$.
* Near one in general position, $P.p(b)$ is the left translate of the
  image of $y_0$ by $j(a(b))$ and $P.δ(b)=d_0 R.\mathrm{factor}(b)$ for
  a fixed complex $d_0$. The Jacobian of $Q$ is specified separately by
  the parabolic motion.
* Take a finite root set, a Levi subspace, [Iwasawa heights](RaoHeights.md)
  $h$ with reference chamber $P_0$, and the following `RaoWeights` data.

For every degree-zero orbit chart for $R$, require `LeviData` and
[extremal data](ExtremalHeights.md). The chart indexes the types. No
condition on its measure, test or polynomial list enters the weight
identities. The listed roots lie outside $P_0$. The characters satisfy
the permitted-list and power conditions and the orders are the prescribed
integral pairings. For every chamber $T$ and every coordinate $ω$ indexed
by $T$, require on the original radical
$$
  \|ρ_ω(n^{-1})v_ω\|^s=\exp(-λ_ω(h(j(n),T))).
$$
Every $ω$ must occur at a chamber on whose restricted roots $λ_ω$ is
nonnegative. The orbit vectors are [algebraic](RaoInverse.md). Near one
in general position the weight on all of $G$ is the twisted weight of
the modified heights for this list. Finally require
[graded walls](GradedWalls.md), including the identification of the root
sum with the normalized pole of one reference vector on each oriented
wall.

## How the conditions fit together

The Lie coordinates give the open orbit domain and additive density.
The [Levi embedding](RaoLevi.md) and [radical coordinates](RaoRadical.md)
allow its compact average and transport to the quotient. Inverting the
radical substitution then supplies polynomial vectors of some common
degree. This explains why the input can be indexed by a chart of degree
zero. The weights transfer unchanged to the chosen degree, and the
intermediate Levi heights can be chosen by projection.

For a fixed target weight, the norm formula and surjectivity onto $U$
show that $\exp(-λ_ω(h(u,T))/s)$ is a field norm. Indeed the finite
supremum norm is attained at a coordinate. This allows the graded wall
comparison for that weight. The resulting galleries and the transported
terminal vector give the [density conditions](DensityGallery.md) before
one passes to the finite stabilizer fibers.
