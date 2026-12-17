# Proof of smooth local lifting for framed torsors

`smoothQuotient` proves both parts of `SmoothQuotientStatement`.

## Loop representatives over a commutative ring

Let $A$ be an algebra over a commutative ring $k$. Start with a smooth affine surjection $X\to\operatorname{Spec}A[[t]]$. Pull back along the zero section `DiscSections.zero` of the disc. The result is affine and smooth surjective over $\operatorname{Spec}A$, so it can be written as an affine test $\operatorname{Spec}B$ by the essential image criterion for `algSpec`. The first projection gives a section at $t=0$ of the base change of $X$ to $B[[t]]$. The naturality of the zero section identifies the two composites to $\operatorname{Spec} A[[t]]$.

The composite $B[[t]]\to B\to B[[t]]/(t)$ of constant coefficient and the map induced by constant series is the quotient map since a series with zero constant coefficient is divisible by $t$. The section at zero therefore gives a point over $B[[t]]/(t)$. As $B[[t]]$ is $(t)$-adically complete, `nonempty_ringPoint_of_quotient` gives a section over the full disc.

For a smooth affine group $G$ over $k[[t]]$, `localLoopRepresentatives` applies this argument to the underlying scheme of a framed $G$-torsor. It is affine by descent and smooth by the torsor shear isomorphism and smooth descent. The criterion `cosetImage` now shows that the pulled-back class comes from a loop coset over $B$.

## Lifting along a generic isomorphism

Let $K$ be an algebraically closed field and $i:H\to G$ a homomorphism over $K[[t]]$ that becomes an isomorphism over $K((t))$. Both groups are smooth, and only $G$ is required to be affine. Given a target class, choose a loop representing its coset over the smooth cover just constructed. By `bijective_loops` this loop lifts along $i$ over the same test $B$. The hypothesis `IsLoopMap` on the natural transformation $p$ identifies the image of the lifted class under $p_B$ with the original pullback. This proves `HasSmoothLocalLifts p`.

Finally `geometricQuotient` uses algebraic closedness to obtain surjectivity on $K$-points and to descend openness along the smooth covers. Thus $p_K$ is a quotient map for the geometric topologies of any two given ind-scheme presentations.
