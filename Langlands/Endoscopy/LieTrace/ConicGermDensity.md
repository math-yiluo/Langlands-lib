# A local Fourier criterion for density on a reductive Lie algebra

`ConicGermDensityStatement` formulates an internal criterion for the distribution on a transverse Lie algebra that occurs in descent at a semisimple point. Its formulation combines the use of dilated Fourier tests in `Endoscopy.Tempered.ShellDescentStatement`, the Lie algebra setting of `Endoscopy.LieTrace.OrbitalHoweProof` and the use of transverse slices in `Endoscopy.LieKernel.CartanSaturationProof`. The statement separates the symmetries and Fourier estimates one can seek in a chart from the analytic conclusion needed for descent. This page states the criterion without proving it.

Let $F$ be a nonarchimedean local field of characteristic zero and $Y$ a finite-dimensional Lie algebra over $F$ with central radical, the module topology and the Borel measurable space. Fix a continuous nontrivial unitary additive character, a symmetric nondegenerate Lie-invariant bilinear form $\beta$ on $Y$ and additive Haar measure $dy$. Write $A$ for `pairingFourierSB` with these choices. Let $D$ be a complex distribution on Schwartz–Bruhat tests on $Y$.

## Symmetries at zero

`ScalesOn D U g c` means that $D(f\circ g)=cD(f)$ when both tests have support contained in $U$. The definition quantifies over two tests related by the indicated pointwise equality on all of $Y$.

`InnerGerm F D` requires both of the following properties.

* There is a single neighborhood $U$ of zero such that for all sufficiently small $x$ the series for $\exp(\operatorname{ad} x)y$ sums for every $y$ to $g(y)$ for a Lie automorphism $g$ satisfying `ScalesOn D U g 1`.
* For each $\mathfrak{sl}_2$-triple $(h,z,w)$ in $Y$ and each $t\in F^\times$ there is a Lie automorphism $g$ acting by $t^m$ on the $m$-eigenspace of $\operatorname{ad} h$ for every integer $m$. There are a neighborhood $U$ of zero and a complex scalar $c$ of modulus one satisfying `ScalesOn D U g c`. Both may depend on the triple and $t$.

## Conic vanishing

Let $N=$ `tripleCone Y` consist of zero and all $z$ for which there are $h,w$ making $(h,z,w)$ an $\mathfrak{sl}_2$-triple over $F$. Take any $p\in F^\times$ with $p^h\to 0$ and any sequence $a_n\in F^\times$ approaching zero. For every compact $C$ disjoint from $N$ and every compact open additive subgroup $M$ of $Y$, `ConicTestVanishing` requires that for all sufficiently large $n$,

$$
D\big(y\mapsto (A\mathbf{1}_{x+M})(a_n^{-1}y)\big)=0
\qquad\text{whenever } p^h(x+M)\subseteq C.
$$

The threshold is uniform in $h\ge 0$ integral and $x\in Y$. This condition concerns the Fourier transforms of whole coset indicators. It uses the dilation of a test by pullback along the inverse scalar, without a measure factor.

## Conclusion

Under these hypotheses the criterion asserts the existence of an open neighborhood $U$ of zero and a function $d:Y\to\mathbb C$ integrable on $Y$ for $dy$, such that $D(f)=\int_Y f(y)d(y)\,dy$ for all tests supported in $U$. Only the restriction of the distribution to $U$ is represented.
