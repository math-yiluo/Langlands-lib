# Coroot evaluation on a symmetric root orbit

The change of splitting invariant in Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, pp. 7–8,
involves products over positive roots made negative by an inverse Galois
action. This module derives the corresponding product from the
[norm sequence on one orbit](RootOrbitNorm.md).

`RootOrbitUnits.Coroot` takes a coroot evaluation at each embedding of
the root field into the splitting field. The opposite embedding gives
the inverse evaluation. Galois conjugation transports evaluations, and
the differential of the torus complex kills their images.

`Coroot.kernelMap` multiplies the evaluations of a norm-one tuple on
one positive half of the embeddings. The two coordinates of a pair are
reciprocals, so the sign change of the coroot cancels that of its
argument. To prove independence of the positive half, `Gauge.product_eq`
swaps exactly the pairs on which the two choices disagree. Pulling the
positive half back by a Galois automorphism then proves equivariance.
Regularity here requires that locally constant cochains are regular.

For a unit $x$ fixed by the sign involution, `Coroot.push_eq` computes
the pushed connecting cocycle of $x^{-1}$. At $\sigma$ the product uses
precisely the positive embeddings $i$ for which $\sigma^{-1}i$ is negative,
with argument $i(x)$. The second coordinate is one. `Coroot.pair_product`
therefore evaluates this product at a dual cycle by the character with
kernel the quadratic norms, provided the pairing restricts nontrivially
to the norm-one torus.
