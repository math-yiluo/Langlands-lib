# A nonzero standard column functional after translation

Use the setting of `KPColumnFunctional` over a nonarchimedean local field $F$, with the product of a scalar additive Haar measure on the column space $F^{m+1}$. Fix a unitary additive character $\psi$ of $F$. The standard column character is $\chi(c)=\psi(c_{m+1})$, with coordinates numbered from one.

`Langlands.KazhdanPatterson.MirabolicRank.KPColumnFunctionalNonzeroStatement` assumes a smooth dual vector $\ell$ on a smooth representation $\rho$ of a covered mirabolic group detects a column difference. Thus for some $d,v$ the vector $w=\rho(u(d))v-v$ satisfies $\ell(w)\ne0$. Then for some $g$ upstairs the functional of `KPColumnFunctional` associated with $\ell\circ\rho(g)$ and $\chi$ is nonzero. The conclusion includes its equivariance and the formula for all column differences.

## Proof

The function $f(c)=\ell(\rho(u(c))w)$ is Schwartz–Bruhat by `kpColumnDifferenceSupport`. In `exists_nonzero_frequency`, Fourier inversion for the row pairing forces the Fourier transform to be nonzero somewhere since $f(0)\ne0$. Local constancy and the presence of nonzero constant rows in every neighborhood of zero allow a nonzero frequency. Changing its sign gives $y\ne0$ with

$$
\int \psi(-y\cdot c) f(c)\,dc\ne0.
$$

`kpColumnFunctionalNonzero` realizes $y$ as the last row of an invertible matrix $A$. Lift the Levi element of $A$ to $b$ and take $g=b^{-1}$. The translated dual vector remains smooth by continuity of conjugation. For this dual vector and the difference by $Ad$ on $\rho(b)v$, the standard integral becomes the displayed integral after precomposition of its integrand with $c\mapsto Ac$. Here conjugation by $b$ sends $u(c)$ to $u(Ac)$. The change of variables `integral_mulVec` implies that the standard integral is nonzero, and hence so is the associated functional.
