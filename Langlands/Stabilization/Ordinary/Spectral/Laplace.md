# An invariant compactly supported multiplier for one orbit

This is the multiplier construction in Arthur, *A stable trace formula
III. Proof of the main theorems*, §4, p. 49. Compare Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, chapter 2, Lemma 15.2, p. 182.

## Parameters and normalization

Let $V$ be a finite dimensional real inner product space with Euclidean
volume and $W$ a finite group acting on $V$ by linear isometries $\rho$
and on a set $X$ of parameters. Suppose $x\mapsto\ell_x$ embeds $X$
as a set of continuous real linear maps $V\to\mathbb C$ satisfying

* $\ell_{wx}(\rho(w)v)=\ell_x(v)$ for all $w,x,v$,
* for every $x$, some $w$ has $\ell_{wx}=-\overline{\ell_x}$,
* $\operatorname{Re}\ell_x(v)\le r\|v\|$ uniformly in $x,v$.

These are the equivariance, Hermitian orbit and strip conditions.
`Multiplier.laplace` uses the positive exponent
$$
 \widehat f(z)=\int_V \exp(z(v)) f(v)\,dv .
$$
`exists_laplace_peak` constructs, for every $\nu\in X$, a $W$-invariant
$f\in C_c^\infty(V,\mathbb C)$ with $\widehat f(\ell_x)$ real and in
$[0,1]$ for every $x$, attaining one precisely when $wx=\nu$ for some
$w\in W$.

## Proof

`transforms` is the image of $C_c^\infty$ under restriction of the
transform to the given parameters. Each such transform is bounded
there by $\int_V e^{r\|v\|}|f(v)|\,dv$. Products are realized by the
convolution $\int_V f(u)g(v-u)\,du$. To prove the product identity,
multiply the two functions by the exponential character, use its
additivity in the exponent and apply `integral_convolution`.

In the subspace `invariantTransforms` the restriction is invariant
under $W$. This subspace is closed under complex conjugation. Indeed
the test $v\mapsto\overline{f(-v)}$ gives the conjugate of the value
at $-\overline{\ell_x}$, which is conjugate to the original value
by the Hermitian orbit condition and invariance.

Take a smooth compactly supported bump of integral one and multiply
it by $\exp(-\ell_\nu(v))$. The resulting test has transform one
at $\ell_\nu$. Translating it by $u$ multiplies its transform by
$\exp(\ell_x(u))$. Summing the translated test over the isometries
$\rho(w)$ gives the orbit sum of the translated transform by invariance
of Euclidean volume. These are the inputs to `exists_orbit_peak`, using
the evaluations at a basis of $V$ to separate parameters. That theorem
gives the required transform in `invariantTransforms`. Finally average
a test realizing it over $W$, this time dividing by $|W|$. Its transform
on $X$ stays the same and the test itself becomes invariant.

The construction is independent of the trace formula. In applying it
to infinitesimal characters one must identify their parameter space
and verify the displayed conditions. Decay at large imaginary part and
the global truncation estimate are separate from the peak property.
