# Restricting the rational weighted character map at each height

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6, p. 338, apply (2) to the output of the weighted character map and
identify its right side with that of (1). `RationalSliceStatement` gives
that evaluation on almost compact representatives.

Work over a non-archimedean local field of characteristic zero. Let $M$ be
the ambient Levi of $X$, with inclusion data $L$, and $B$ the smaller
Levi. Use a compact test restriction $P$ from $M$ to $B$ with a compatible
height inclusion $A$. Its two point maps come from an untwisting extension
$T$ for the automorphism of $B$. Write $i$ for the group inclusion, $t$
for the twisting point and $q$ for the abelian quotient, with $d=q(t)$.
Use the hypotheses of `LeviSliceStatement` on $T$, the quotient, measures
and `HeightAxes` $S$. In particular $q$ is invariant under the automorphism
of $M$, the image of the center has finite index, and the Haar measures
satisfy `LevelVolume`. In lattice coordinates $e$ on $M$ the second
component of the splitting $j$ of each point height must be $h(q(m))$.

Suppose $Φ$ satisfies `IsRationalPhi` for $L$, $e$, the total torus measure
and the family $J$. This includes the map and family of any
`WeightedPadic.Rational.Solution` with those data. There is a compatible
almost compact restriction $R$. For every tempered pair $τ=(ρ,U)$ on $M$
the restriction of $ρ$ is admissible and one can realize all its continuous
compact character twists $τ_χ$ as in `LeviTwists`. For an almost compact
input $f$ and any representative $φ$ of $Φ f$, the test $Rφ$ represents
the restriction of $Φ f$.

At each height $a$ of $B$, put $y=A(a)$, let $g$ be the slice of $f$ at the
ambient height of $y$ under $L$, and put
$c_χ=\text{rationalCoefficient}(e,dt,J,τ_χ,y,g)$, with value zero for
discontinuous $χ$. The second coordinate of $j(e(y))$ is $h(d)$, only
finitely many $c_χ$ are nonzero, and

$$
\operatorname{tr}_{ρ\circ i,\,ρ(t)U}((Rφ)_a)
 = \operatorname{vol}(K)^{-1}\sum_{χ:K\to\mathbf C^\times}
     \widetilde χ(d)^{-1} c_χ.
$$

Here $K$ is the compact open subgroup of the quotient in $S$. The
statement computes the restricted trace. Comparing it with an independently
constructed weighted character of the smaller group requires further
information about induction and weights.
