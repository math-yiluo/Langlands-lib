# Power frames and regular slices in quasi-split unitary type

`Langlands.Endoscopy.UnitaryRegular.UnitaryPowerSlicesStatement`
specializes `PowerSliceData` to the quasi-split unitary group in the
regular orbit comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. The half-trace convention is the one in the
unitary Lie algebra pairing of Appendix D.5.

Let $F$ be a nonarchimedean local field of characteristic zero and
$a\in F^\times$ a nonsquare. Give $E=F[\tau]$, $\tau^2=a$, the spectral
extension norm of the local field norm. Use the group of isometries of
the signed antidiagonal in size $n$, acting by conjugation on its Lie
algebra $Y$ with entrywise maximum norm. The locus consists of $x\in Y$
with $x^l=0\iff n\le l$ for every natural number $l$.

For $0\le j<n$, `unitaryPowerWeight` gives $u_j=\tau$ if $j$ is even
and $u_j=1$ if $j$ is odd. The continuous family of linear maps and the
invariants in `PowerSliceData` are
$$
C_x(z)=\sum_j z_j u_j x^j,\qquad
\chi_j(x)=\tfrac12\operatorname{Tr}_{E/F}(\operatorname{tr}(u_j x^{j+1})).
$$
At each point of the locus $C_x$ is injective and the image of $C_w$
equals the Lie centralizer throughout a neighborhood of $x$.

For a germ of dimension $n(n-1)$ with regular terms at points of this
locus, take the exponential chart, contracting nonzero square ray, Haar
measures and frame masses of `PowerSliceData`. Require a nonempty row
covering one full fiber of $\chi$, with distinct orbits in each family.
For each incidence of a regular point $x_r$ with row orbit $j$ along
the ray, the weight must be $\Delta_r a_j/c_r$, where $a_j$ and
$c_r\ne0$ are the respective frame masses. Then $\chi$ is continuous
and invariant and `RegularSlices` holds with the factors $\Delta$.
