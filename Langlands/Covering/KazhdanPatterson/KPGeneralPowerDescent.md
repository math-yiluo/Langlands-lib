# Descent of matrix powers without regularity

Let $K$ be a number field containing a primitive $n$-th root of unity,
with $n>0$. Suppose `KPMezoAssumptionOne n r c` holds. For
$g\in\mathrm{GL}_r(K)$, `kpAlmostEverywherePower n g` means that $g$
is an $n$-th power at all but finitely many finite places.
Under this condition `kpCharpolyPower_of_eventually_pow` proves that the
class of $X$ is an $n$-th power in $K[X]/(\chi_g)$. By
`kpCharpolyPower.exists_root` this gives a rational matrix root in $K[g]$.
The argument extends the power descent used on the regular locus in the
geometric comparison to matrices with arbitrary Jordan blocks.

## Determinants on eigenspaces

For a linear map $T$ over a field and a scalar $a$, the $a$-eigenspace
$S$ of $T^n$ is stable under $T$. Write $m=\dim S$. Taking determinants
on $S$ gives

$$\det(T|_S)^n=a^m.$$

`pow_of_eigenvalue_pow` deduces that $a$ is an $n$-th power whenever
$\gcd(m,n)=1$. If $g=x^n$ and $a$ is any root of $\chi_g$ in an extension
field, take $T$ to be $x$ over that field. Here $1\le m\le r$, so the
rank coprimalities give the required condition in `pow_of_root_charpoly_pow`.
Applying this to each residue field of the characteristic polynomial algebra
and using `kpCharpolyPower_iff` proves `kpCharpolyPower_iff_gl_pow` over
any field of characteristic zero under the same rank hypothesis.

## Descent

Each residue field $L$ of $K[X]/(\chi_g)$ is a finite extension of $K$.
The image $u$ of $X$ is a unit and a root of $\chi_g$. Almost all finite
places of $L$ lie over places where $g$ has a root. For each such place,
compatibility of the completion maps identifies the image of $u$ with a
root of the characteristic polynomial of the local matrix after extending
scalars. The determinant argument shows that this image is an $n$-th power.
The unit power theorem `Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow`
applies since $L$ contains a primitive $n$-th root of unity. This gives the
required residue field roots. The Artinian lifting criterion combines them.
