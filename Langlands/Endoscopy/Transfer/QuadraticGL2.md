# The quadratic character in twisted transfer for GL₂

`Langlands.Endoscopy.Transfer.QuadraticGL2.QuadraticGL2Statement` gives a matrix formula for the regular transfer value on the nonsplit torus. It uses the identity automorphism of $G=\mathrm{GL}_2(F)$ and a nontrivial character of $G$. The corresponding spectral condition is $\pi\simeq\omega\otimes\pi$, as in Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Introduction, p. 1 (PDF p. 6, `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`). The statement concerns the geometric side.

## The regular orbit

Use J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*, §2, pp. 729–731 (PDF pp. 4–6, `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256 `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`). Take $E=F(\eta)$, $\eta^2=d$ nonsquare, in characteristic zero. The first two clauses ask for index two of $N=N_{E/F}(E^\times)$ over nonarchimedean local fields and over $\mathbb R$. The remaining assertions use only the index hypothesis on the field. Let $\kappa$ be $1$ on $N$ and $-1$ on its complement. The character `detTwist` is $\omega(g)=\kappa(\det g)$. Multiplicativity follows from the index-two multiplication rule. The statement requires $\omega\ne1$ and $\omega(g)^2=1$ for all $g$.

In the basis $(1,\eta)$ of p. 731, `mulRep` sends $z=a+b\eta\in E^\times$ to
$$
 y=\begin{pmatrix}a&db\\ b&a\end{pmatrix}.
$$
For $b\ne0$ the statement identifies the full centralizer with the image of `mulRep`, contained in $\ker\omega$. The conjugates $g^{-1}yg$ are exactly the invertible matrices of trace $2a$ and determinant $N_{E/F}(z)$. Thus there is a single rational orbit. With indices starting at zero, the lower-left entry of $x=g^{-1}yg$ satisfies
$$
 x_{10}\det(g)=b(g_{00}^2-dg_{10}^2).
$$
The parenthesis is a nonzero norm. The statement gives the resulting equality $\kappa(x_{10})=\kappa(b)\omega(g)$, with `normWeight` extending $\kappa$ by zero at zero.

## Orbital formula

In the notation of pp. 729–730, choose the order $(z,\bar z)$ and the same order for a regular reference $r=a_0+b_0\eta\in E^\times$. Put
$$
 D(z)=\frac{v(4db^2)^{1/2}}{v(N_{E/F}(z))^{1/2}},\qquad
 d_r(z)=L\,\kappa(b/b_0)D(z).
$$
These are `discr` and `llWeight`. The numerator comes from $(z-\bar z)^2$ and the ratio in the sign from $(z-\bar z)/(r-\bar r)$. The absolute value $v$ and scalar $L$ are parameters. The source takes the local absolute value and $L=\lambda(E/F,\psi)$ for a nontrivial additive character. For norm-one $z$ the statement compares both the matrix and the weight with `llEmbed` and `llFactor` of [EllipticSL2.LabesseLanglands](../EllipticSL2/LabesseLanglands.md).

For a second countable topological ring structure on the field, Borel structure and Haar measure on $G$, and an [OrbitMeasure](Orbital.md) on the full centralizer and its left quotient, the asserted identity is
$$
 d_r(z)\,O_y^{1,\omega}(f)=L\kappa(b_0)D(z)\, O_y(x\mapsto\kappa(x_{10})f(x)).
$$
The left side is the regular transfer value of p. 730, with $\omega(g)f(g^{-1}yg)$ integrated over $E^\times\backslash G$. The right side uses `entryWeight` and an ordinary integral on the same quotient. This derived identity combines the two displays on p. 730 with the entry computation on p. 731. Both integrals use the raw convention. The discriminant occurs once, in the coefficient. The comparison is stated for arbitrary functions using total Bochner integrals. It gives neither convergence nor the smooth extension of Lemma 2.1. This file states the comparison.
