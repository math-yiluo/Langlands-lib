# Index of powers modulo the covering center on an elliptic torus

`kpEllipticPowerIndex` proves `KPEllipticPowerIndexStatement`. Let $E/F$ be a degree $r$ extension of nonarchimedean local fields with the module topology, with $F$ of characteristic zero containing a primitive $n$th root of unity and $n>0$. Put $d=\gcd(n,r-1+2rc)$ and $m=n/d$. In the field model $E^\times$ of an elliptic torus, the subgroup of scalar $m$th powers describes the projected center under the hypotheses of `cover_mem_center_iff_scalarCenterExponent`. For $C=$ `kpCharacterLiftConstant F r n c`, the theorem gives positivity of $C$, finiteness of the index and

$$
[E^\times:(E^\times)^n (F^\times)^m]=(n/C)^2.
$$

## Derivation

`kpPowerScalarIndex` first computes the contribution of the scalar subgroup for any commutative group with a scalar map and a norm whose composite on scalars is the $r$th power. If the image of $x^m$ is an $n$th power, then in $F^\times/(F^\times)^n$ the class of $x^m$ is killed by $r$ by the norm and by $r-1+2rc$ by the choice of $m$. The class is therefore trivial. The scalar kernel calculation in `KPTensorCharacterIndex` identifies the possible $x$ as the $d$th powers. Relative index multiplicativity gives the claimed contribution $[F^\times:(F^\times)^d]$.

Apply this with the field norm. By the local power index theorem the full index in $E^\times$ is $n^2/|n|_E$, and `residueNormalizedAbsoluteValue_norm` gives $|n|_E=|n|_F^r$. The base field contribution is the square of `kpLocalDegreeFactor F d` by the degree computation in `KPTensorCharacterIndex`. Dividing gives the stated index.
