# Coordinates of the null-vector stabilizer

For an algebra $D$ over a commutative ring $R$, take an involution $\sigma$, an invertible symmetric element $a$ and $c\in R$ with $c+c=1$. Write $N$ for `frameNullGroup`, the subgroup of the triple isometry group fixing $(0,1,0)$, and $L$ for `frameLineGroup`, the group of units $u$ such that $\sigma(u)au=a$.

The equivalence `frameNullCoordinates` identifies the **set** $N$ with $L\times D\times D^-$, where `frameSkew` is the submodule $D^-$ of skew elements. The first entry of the first column gives the homomorphism $u$. The last column is $(p,q,1)$ and gives the coordinates $p$ and $s=q+c\,\sigma(p)ap$. The last column is isotropic, so $s$ is skew.

These formulas follow from `exists_frameLineData` and `IsFrameLineData.apply` in `HermitianFrameLine`. They determine the isometry on every vector. Conversely, set $q=s-c\,\sigma(p)ap$ and compose the line isometry with `frameRadical` to realize the coordinates. Evaluation on columns gives
\[
  p(gh)=p(g)+u(g)p(h),\qquad
  q(gh)=q(g)+q(h)-\sigma(p(g))a u(g)p(h).
\]
Consequently $s(gh)-s(g)-s(h)$ depends only on $p(g),u(g),p(h)$. The formula for $p(g^{-1})$ follows from the product law, while pairing the last vector with its inverse image gives $q(g^{-1})=\sigma(q(g))$.
