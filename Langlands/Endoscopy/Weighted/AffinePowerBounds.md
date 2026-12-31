# Bounds on regular functions of a sequence of integral points

The intended application is to powers of a generic centralizer point. An integral frame for the ambient group can depend on the valuation. The following argument allows the embedding of the centralizer to depend on it as well.

Let $L$ be a field, $D=\operatorname{Spec} L$, $V$ a valuation subring, and $j:D\to\operatorname{Spec} V$ the canonical map. For a point $z:D\to Z$, `valueAt` is the homomorphism on global sections followed by the canonical identification of $\Gamma(D,\mathcal O_D)$ with $L$.

In `affine_denominator`, take $Y$ affine over $\operatorname{Spec} V$ and $Z$ its generic fibre. Suppose each $L$-point $z_n$ over $D$ in a sequence on $Z$ projects to the restriction along $j$ of a map $\operatorname{Spec} V\to Y$. For every global function $a$ on $Z$ there is a single nonzero $d\in L$ with $d a(z_n)\in V$ for all $n$.

Indeed, consider functions admitting such a denominator in $V\setminus\{0\}$. They form a subring, since the product of two denominators works for the sum as well as the product. Functions pulled back from $Y$ take values in $V$ by naturality of the global sections isomorphism for spectra. For a constant $c$ use $1$ if $c\in V$, and $c^{-1}\in V$ otherwise. These two images generate the coordinate ring of $Z$ because global sections turn this affine pullback into a pushout. This proves the bound without a finite generation assumption.

In `closed_fibre_denominator` let $Y\to X$ be affine and $Z$ its fibre along $x:D\to X$. Fix a lift $r:\operatorname{Spec} V\to X$ with $jr=x$ in diagrammatic order. Let $J\hookrightarrow Z$ be closed. Suppose the sequence of points on $J$ maps to $D$ by the identity and its images in $Y$ extend over $r$. Since $Z$ is affine, a global function on $J$ extends to $Z$ by surjectivity on coordinate rings. The pullback pasting property identifies $Z$ with the generic fibre of $Y\times_X\operatorname{Spec} V$. The extensions give points of this affine model, so `affine_denominator` applies.

Finally let $L/k$ be a field extension and suppose a function on $J$ takes the values $c^n$ on the sequence. If for every valuation subring containing $k$ one has a lift $r$ and a closed immersion with the preceding properties, `BoundedPowers.of_closed_fibre` proves `BoundedPowers k c`. Both the lift and the immersion are chosen before ranging over all $n$.
