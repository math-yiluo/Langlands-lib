# The root character on the quadratic extension

Let $E=F(\eta)$ with $\eta^2=d$ nonsquare and write $T=E^1$ for the norm-one torus on $F$-points. The group homomorphism `hilbertMap d` sends $x\in E^\times$ to $x/\bar x$. Its restriction to $T$ is squaring. In characteristic zero its kernel is the image of `scalarUnits` by comparison of imaginary parts. It is surjective, since $1+z$ lifts $z\in T$ unless $z=-1$, in which case $\eta$ works.

`IsChi d χ` is the algebraic restriction condition on the character for the positive root, $\chi|_{F^\times}=\kappa_{E/F}$, with the norm sign of `Local`. Since $x\bar x$ is a norm, `IsChi.conjugate` gives $\chi(\bar x)=\chi(x)^{-1}$. No continuity, existence of an extension of $\kappa_{E/F}$, or local Langlands correspondence is assumed by this calculation.

## Exponent and restriction

Use the coordinate on $T_E$ that gives the first eigenvalue of the matrix in `Splitting`. The upper triangular root is $z\mapsto z^2$. In the character lattice $\mathbb Z$ it is $2$. Dually a value $u$ raised to this cocharacter of $\widehat T$ has coordinate $u^2$. In the Langlands–Shelstad formula for $r_p$, restriction to the extension side has one symmetric orbit, the gauge positive on $2$, one coset representative $w_1=1$ for the stabilizer of the pair, and $v_0=1$. The character value therefore occurs with exponent $\lambda_1=2$. See Langlands–Shelstad, *On the definition of transfer factors*, §2.5 before Lemma 2.5.A and §2.6 (PDF pp. 16, 19), and Kaletha, *On L-embeddings and double covers of tori over local fields*, Definition 3.4.5 (p. 1245).

`rootParameter χ` defines this specialization directly on $E^\times$. The proof of `IsChi.parameter` gives
$$
   \chi(x)^2=\chi(x/\bar x).
$$
Thus, in characteristic zero, `IsChi.comparison_iff` characterizes `inverseRestriction χ` as the unique $\theta:T\to\mathbb C^\times$ for which $\chi(x)^2\theta(x/\bar x)=1$ for all $x$. Uniqueness follows by surjectivity.

Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, displays the diagonal entries $\chi(e),1$ and below uses the pullback $e\mapsto\theta(e/\bar e)$. In the coordinate $u\mapsto[\operatorname{diag}(u,1)]$ the first entry needs the square for that comparison. Indeed, under `LocalClasses d`, `IsChi.no_unsquared_comparison` evaluates on a scalar outside the norm group. Its Hilbert image is $1$ while its character value is $-1$. The squared expression recovers the inverse restriction used in the example. These statements concern the restrictions on units and do not construct the Weil group embedding.
