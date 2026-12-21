# Relative Artin vanishing for a single ordinary degree

Let $f:Y\to X$ be affine and locally of finite type, with $X$ separated and of finite type over a finite field or its algebraic closure. Assume ℓ is invertible in the field. The predicate `PushStable ℓ f` allows the use of the restricted derived direct image on bounded constructible complexes with condensed $\overline{\mathbf Q}_\ell$ coefficients.

Suppose $\dim Y\le d$ and the ordinary cohomology of $K$ vanishes outside degree $b$. Then `AffineArtinStatement` requires
$$
\mathcal H^i(Rf_* K)_{\bar x}=0\quad\text{if}\quad i+\dim\overline{\{x\}}>b+d.
$$
Here $\bar x$ is the geometric point used by `stalk` at $x$. The two ordinary bounds on $K$ allow the zero complex.

This is the single sheaf estimate in the affine vanishing argument of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Théorème 4.1.1, pp. 102–103. The input bound follows from the dimension of the whole source. Placing the sheaf in degree $b$ shifts the estimate by $b$. This form can be used on the reduced closed support of each ordinary cohomology sheaf separately.
