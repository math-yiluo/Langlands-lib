# Regular elliptic supercusp tests from residue characters

`exists_kpAffineEllipticTest` proves `KPAffineEllipticTestStatement`. Let $F$ be a
nonarchimedean local field of characteristic zero whose residue field $k$ has an
element different from $0$ and $1$. For every $d=m+1$ there is a Schwartz–Bruhat
function on $\mathrm{GL}_d(F)$ taking the value $1$ somewhere, with vanishing
constant terms in the sense of `IsGLSupercuspForm` and vanishing nonelliptic
orbital integrals. Every point $g$ where the function is nonzero lies in the
pro-unipotent Iwahori radical $I^+$ and is regular elliptic. So is $g^n$ whenever
$n$ has nonzero image in $k$. The orbital integral at each such $g$ is nonzero
for every compatible choice of measures in the statement.

## Construction and proof

This is a multiplicative Fourier average of the affine tests used in
`Langlands.Representation.AffineGeneric.SelectionTest`. Choose a uniformizer,
a nontrivial additive character $\psi$ of $k$ and a nontrivial multiplicative
character $\chi$ of $k$, extended by zero. The assumption on $k$ supplies $\chi$
by character duality. For the cyclic coordinates $a_i$ on $I^+$ put
$D=\prod_i a_i$. Weight each affine test with parameter $r\in k^d$ by
$\prod_i\chi(r_i)$ and divide the sum by the $d$-th power of the nonzero Gauss
sum $G(\chi,\psi)$. The sum factors into one-variable sums
$$
\sum_{b\in k}\chi(b)\psi(ba_i)=\chi^{-1}(a_i)G(\chi,\psi).
$$
For $a_i=0$ this follows from the vanishing character sum. Thus
`kpAffineEllipticTest` equals $\chi^{-1}(D)$ on $I^+$ and zero elsewhere. The
selection set for $D=1$ is nonempty. Only parameters with all entries nonzero
contribute, so vanishing of constant terms follows from the affine generic tests.

Nonvanishing forces $D\ne0$, which implies regular ellipticity by the affine
coordinate criterion. Additivity of each coordinate gives
$D(g^n)=n^dD(g)$ on $I^+$. Conjugacy invariance of regular ellipticity proves
vanishing on nonelliptic orbits. On the orbit of a point of nonvanishing,
`coordProd_conj` identifies the function with the indicator of $I^+$ times the
fixed nonzero scalar $\chi^{-1}(D(g))$. The indicator has positive orbital
integral by `orbitalIntegralPositivity`.
