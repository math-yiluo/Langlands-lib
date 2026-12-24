# Ellipticity by taking a product over a Galois orbit

`pairEllipticity` transports a Galois-fixed dual point $v$ of $S$ to a point $z$ of the dual of $T$ by the pullback for $f^{-1}$. Rationality of $f$ ensures that $z$ is fixed. By `kottwitzGroup_exact` the fixed dual of the simply connected preimage torus of $T$ is finite. Thus for some positive $m$, restriction kills $z^m$. Its image is central in $\widehat G$ by hypothesis. Compatibility of the embeddings and injectivity of $j$ show that the image of $v^m$ is central in $\widehat H$. By `toScDual_eq_one_of_central`, restriction kills $v^m$.

To pass from this torsion property to the integral criterion, `fixed_power_lift` starts with any fixed point $w$ of the dual of the simply connected preimage torus of $S$. It extends that character using `KottwitzBoundaryProof.exists_lift`. Its lift has finite Galois orbit by local constancy and compactness. The product over the orbit is a fixed point $v$ restricting to $w^n$, where $n$ is the positive size of the orbit. Thus $w^{nm}=1$ for a positive $m$ as above.

In `elliptic_of_torsion`, a Galois-invariant integral form $q$ gives the character $w(x)=2^{q(x)}$. The power identity forces $q(x)=0$ for every $x$ by taking norms and using injectivity of the integral powers of $2$.
