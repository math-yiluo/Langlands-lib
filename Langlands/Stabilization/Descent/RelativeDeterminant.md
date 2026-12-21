# The relative determinant in the Levi coefficient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.2, p. 706, multiply the Levi coefficient by
$j(\widetilde G)^{-1}j(\widetilde M)$ when changing summation parameters.
The second equality of VI.6.5, p. 709, uses the degree in vol. 1, I.3.3
(2), p. 61. `RelativeDeterminantStatement` compares these factors.

Let $A$ and $B$ be the global data of the ambient datum $D$ and Levi
datum $E$, respectively. Write $X_G$ and $X_M$ for the character
lattices of the identity components of the Galois-fixed dual centres,
represented by `CentreModel.splitLattice`. Suppose a finite free relative
character lattice $X$ is given with a short exact sequence

$$0\longrightarrow X\xrightarrow{\iota} X_M\xrightarrow{q} X_G
\longrightarrow 0$$

intertwining the twists. This is the lattice description when restriction
to the ambient connected centre has kernel the relative characters. The
sequence and its compatibility are hypotheses. The statement does not
construct a Levi embedding or identify the disconnected fixed groups.

On $X$ let $d=1-\theta$. Then $\ker d^2=\ker d$ and
$J=|\det(d_{\mathbb Q}\mid X_{\mathbb Q}/\ker d_{\mathbb Q})|$ is
positive. In the notation of `Coefficient.Global`,

$$j(B)=Jj(A),\qquad j(A)^{-1}j(B)=J,\qquad
\operatorname{iPrimeLevi}(A,B)=J\operatorname{iLevi}(D,E).$$

Thus the coefficient adjustment is the determinant on the relative
lattice appearing in the fixed-parameter count. This comparison follows
from multiplicativity on the quotients by the fixed spaces.
