# The transverse coset on a relative Levi line

This module derives the two fixed-centre facts used in the last part of
Halleck-Dubé, Lemma 16.22, pp. 164–165, including the role of the
surjectivity argument in footnote 3. Let $i$ be a root outside the original
Levi $M$, with coroot $x$. Write $Y$ and $Y'$ for the original and induced
fixed Levi centres and $K$ for the subgroup of $Y'$ killed by $x$.

* `transverse_product` proves $KY=Y'$. The invariant cut for $M$ shows
  that adding $i$ strictly decreases its fixed flat, hence the kernel of
  $x$ in $Y$ has infinite index in $Y$. If $x$ belonged to the rational
  span of the integral relations $A$ of $Y$, `annihilator_relIndex_iff`
  would give finite index. Consequently $A\cap\mathbb Z x=0$.
  Taking annihilators gives $Y\ker(x)$ equal to the full dual torus.
  Intersecting with $Y'$ proves the claim.
* `transverse_finite` considers a Levi $N$ containing $i$ with relative
  space of dimension one. The fixed flat for $M\cup\{i\}$ contains the
  flat for $N$ and is strictly smaller than the flat for $M$. It must
  equal the flat for $N$ by orthogonal decomposition. The fixed centre
  of $N$ therefore has finite index in $Y\cap K$. Ellipticity of the
  inducing datum gives finite index of $Y\cap K$ in $K$.

`rootTable` has ordinary value $z$ on nodes containing $i$ and zero on
other nodes. The two facts above allow `evaluate_rootTable` to apply
`LeviCoset.evaluate_incidence` to the node obtained by adding $i$ to
the inducing subsystem. The endoscopic expansion on $N$ equals $z$.
The argument takes the ordinary table as input.
