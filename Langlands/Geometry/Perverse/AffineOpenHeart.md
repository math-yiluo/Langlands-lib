# Affine open direct image and extension by zero on the perverse heart

Let $j:U\hookrightarrow X$ be an affine open immersion between separated schemes of finite type over a finite field $k$, with $\ell$ prime to the characteristic. For a middle perverse sheaf $K$ on $U$, `AffineOpenHeartStatement` asserts that $Rj_*K$ and $j_!K$ both lie in the middle perverse heart on $X$. Here `K.obj` is the underlying bounded constructible complex with condensed $\overline{\mathbf Q}_\ell$ coefficients. `PushStable` and `OpenExtensionStable` give the bounded constructibility needed to define `push` and `extendByZero`.

This specializes Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Corollaire 4.1.3, p. 103. An open immersion is quasi-finite in this affine case. Applying both halves of t-exactness at degree zero gives the stated heart memberships. The statement concerns the derived objects themselves, before taking any perverse cohomology.
