# Evaluation of the central character of a twisted GL block

`Langlands.Endoscopy.CoTempered.detTwistScalar` proves
`DetTwistScalarStatement`. It computes the action relevant to the central
character in AGIKMS, arXiv 2410.13504v3, Theorem C.1.3 on p. 167 and the
application to Lemma 7.2.3 on p. 125. The paired statement page gives the
source and explains the restriction from $E^\times$ to $F^\times$.

## Scalar action

Identify the topology on $E$ with the one in `T` and use the corresponding
valuation and local field structure. Supercuspidality supplies admissibility.
Together with irreducibility and unitarizability this gives a unitary central
character $\chi$ of $\rho_0$ by `Langlands.unitarizableCentralCharacter`.

Let $a$ be the image of $t\in F^\times$ in $E^\times$, let $c=aI_k$ in the
center of $GL_k(E)$, and set $d=|\det c|_E^s$. Every vector of $\rho$ has the
form $e(v)$ for the linear equivalence in `IsDetTwist`. Its transformation
rule gives

$$
 \rho(c)e(v)=d\,e(\rho_0(c)v)=d\chi(c)e(v).
$$

At the prescribed Levi point the second factor acts by the identity.
Thus the tensor action is multiplication by $z=d\chi(c)$ on pure tensors.
Additivity extends this to the entire module by `TensorProduct.inductionOn`.

## Absolute value

Since $d\geq0$ and $|\chi(c)|=1$, we have $|z|=d$. The proof uses
`normalizedAbs_ofInstances` and `residueNormalizedAbsoluteValue_norm` from
`Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight` to write
$|a|_E=|N_{E/F}(a)|_F$. The module topology hypothesis is used here.
`Algebra.norm_algebraMap` gives $N_{E/F}(a)=t^{[E:F]}$.
Finally `LocalFieldData.determinantNorm_scalar` gives $|\det c|_E=|a|_E^k$,
and the power laws give $|z|=|t|_F^{[E:F]ks}$ for every real $s$.
