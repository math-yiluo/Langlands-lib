# Vanishing on the closed complement of a lisse stratum

`lisseBoundary` proves `LisseBoundaryStatement` for a smooth irreducible
affine scheme $X$ of relative dimension $d$ and finite type over a finite
field or its algebraic closure, with $\ell$ invertible on $X$. The proof
uses the dimension drop from Beilinson, Bernstein and Deligne, *Faisceaux
pervers* (1982), Lemma 4.3.2, pp. 112–113. The dualizing complex on the
entire complement handles maps into the shifted lisse sheaf.

Write $j:U\to X$ for a nonempty open immersion and $i:Z\to X$ for its closed
complement. Let $K$ be perverse with lisse cohomology. By `lisseHeart` we
may write $K=M[d]$ with $M$ lisse. Take any perverse $A$ with $j^*A=0$.
If $A=0$, both Hom groups vanish immediately. Otherwise its support meets
$Z$, so $Z$ is nonempty. Since $U$ is dense, $Z$ has finite dimension $e<d$.

* For maps $K\to A$, the closed adjunction unit identifies $A$ with
  $i_*i^*A$. The lower half of `ClosedBounds` gives $i^*A$ a perverse
  lower bound of zero. The ordinary upper bound $-d$ on $i^*K$ implies a perverse upper bound $-1$ since $e<d$. The
  adjunction identifies each map with a morphism that vanishes by
  perverse orthogonality.
* For maps $A\to M[d]$, shift by $-d$ and write $T=A[-d]$. By
  `lisseVerdierDual`, it suffices to prove vanishing of maps from
  $D_XM\otimes T$ to the dualizing complex. The tensor product restricts to
  zero on $U$. We may therefore use the closed adjunction unit again, then
  identify proper direct image with direct image with compact supports.
  Shriek adjunction and monoidality reduce the pairing to one on $Z$.
  There $i^*D_XM$ has ordinary upper bound $-2d$, while $i^*T$ has perverse
  upper bound $d$. Their sum is $-d<-e$, so `dualizingVanishing` applies.

These are the two clauses of `NoBoundary`. In particular a monomorphism
from $A$ or an epimorphism onto $A$ would force $A=0$.
