# Infinitesimal characters from sections at height zero

`HeightSectionParametersStatement` is an internal step in counting normalized split exponents in the discrete spectrum. Take a number field $F$, an affine group scheme $G$ with affine and locally finite type structure morphism, a standard parabolic family for $G$, and an index $J$ in this family. Write $P$ for its parabolic and $U$ for the unipotent radical. Fix a smooth structure of relative dimension $d$ on $G$ and a proof of the adelic differential commutator identity. The family supplies connected reductivity of $G$.

The complexified Lie algebra $L$ of $G_\infty$ is finite dimensional with central radical. One can choose a split Cartan $H$ of $L$, a complex-linear injection
\[
 D:\operatorname{Hom}_{\mathbb R}(\mathfrak a_P,\mathbb C)\longrightarrow H^*,
 \qquad \mathfrak a_P=\operatorname{Hom}_{\mathbb Z}(X_F^*(P),\mathbb R),
\]
and an integer $b\ge 0$. For any Iwasawa compact $K$ for $P$ and finite-dimensional subspace $W$ of complex functions on $G(\mathbb A)$, there is a finite set $B\subset H^*$ with $|B|\le b\dim_{\mathbb C}W$.

Consider a nonzero function $\varphi$ on $G(\mathbb A)$ left invariant by the image of $U(\mathbb A)$. Assume all its infinite slices are plot-smooth and the centre of the enveloping algebra acts on them by common scalars $c(z)$. Suppose the normalized split action `fam.normalizedAction` on $\varphi$ is multiplication by $\exp(\ell(H_P(x)))$ for every positive split element $x$, with $H_P$ the character logarithm and $\ell:\mathfrak a_P\to\mathbb C$ real-linear. This requires a pure exponential. Assume also `heightSection fam J hK φ 0` belongs to $W$. Then $c$ is the value function of an algebra character with Harish-Chandra parameter $a+D\ell$ for some $a\in B$.

The section at zero equals $g\mapsto\exp(-\ell(H_P(g)))\varphi(g)$ using the Iwasawa height of $g$. Thus its restrictions along all infinite Levi translates have a single common multiplicative twist. The parameter shift in `AdelicLeviParameterLinesStatement` has the opposite sign to the derivative of this twist. Pairing the derivative with smooth split rays detects every nonzero $\ell$. This accounts for the injection and the plus sign above. The result assumes a finite-dimensional space of sections and gives no bound on the dimension of such a space in a spectral application.
