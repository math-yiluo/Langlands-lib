# Comparing first-variable truncated kernels

`KernelComparisonStatement` uses the full adelic group $A$ of an affine connected reductive group locally of finite type over a number field $F$ in `Type`. Use the rational image $\Gamma$, canonical positive split centre $Z$ and quotient $Q=Z\Gamma\backslash A$. Choose a monomorphically embedded maximal split torus, generic cocharacter, relative reflection data, Iwasawa compact $K$ for the minimal parabolic and bijective restriction of real character parameters there. Assume `Compatible` for an $F$-automorphism acting on arguments by $b=\theta^{-1}$ and the character and parameter maps $\sigma,w$.

Let $\omega$ on $A$ and $\chi$ on $Z$ be continuous unitary characters. Require $\omega$ trivial on $\Gamma$ and every standard adelic radical, and $\chi(z)=\omega(bz)\chi(bz)$. When $\chi$ is trivial on $Z\cap\Gamma$ the result also supplies `RationalPullback.Central.Datum` with automorphism $\theta$ and these two characters. The compatibility in that datum is obtained by substituting $z=\theta t$.

Take a `KernelTest` $f$ of inverse central character $\chi^{-1}$, and write $K_f(x,y)$ for `column f y x`. For $a\in A$, `twistedColumn` is the following function of $x$ at fixed $y$.
$$
L_y(x)=\omega(b(xa))\sum_{\delta\in\Gamma}(f\circ b)((xa)^{-1}\delta\theta(y)).
$$
This uses the second-argument convention of Getz–Hahn, *An Introduction to Automorphic Representations*, §18.5, p. 487, (18.33) and the following paragraph, and the weighted action of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1204. The test changes to $f\circ b$ because the pullback acts on the first variable. Reindexing by $\delta\mapsto b\delta$ gives $L_y(x)=\omega(b(xa))K_f(b(xa),y)$. Both kernel sums have finite support uniformly on compact sets in their arguments.

For every parameter $p$, `KernelComparison` asserts that $\Lambda^p L_y$ is a section of character $\chi$ and
$$
(\Lambda^p L_y)(x)=\omega(b(xa))\left(\Lambda^{wp}[t\mapsto K_f(t\,b(a),y)]\right)(b x).
$$
For $a\in K$ the right side also equals $\omega(b(xa))(\Lambda^{wp}K_f(\cdot,y))(b(xa))$. Every displayed truncation comes with `ConvergesAt`, giving integrability of the normalized constant terms and finite support of the coset cutoffs. This follows by applying `EquivarianceStatement` to the columns in `KernelFinitenessStatement`, using the expansion of Arthur, *An introduction to the trace formula*, §13, p. 68, (13.1). The transformation law in `SplitCentreStatement` preserves the first character. The second character $\chi^{-1}$ factors through truncation in the first variable by scalar linearity.

## Input to regularization

`truncatedDiagonal` sets $y=x$ **after** truncation in $x$. The two central characters cancel, and rational invariance holds in both variables. The result supplies the unique scalar function $k_p:Q\to\mathbb C$ whose pullback equals both sides of the comparison at $y=x$. At $b=1$, $w=1$, $a=1$ and $\omega=1$ this is the ordinary first-variable truncated diagonal.

This specifies the integrand and parameter change for a later comparison using `RestrictionSplitCentre.canonicalMeasure`. One would still need to justify measurability and integrability or a regularization of this family, relate it to the desired geometric and spectral truncations with the chosen Haar normalizations, and control the dependence on $p$ before extracting a constant term. Pointwise finiteness does not give these global estimates. `ArthurTruncation.truncationProjection` has its own choices of compact and parameter hypotheses. The isotypic trace identities such as `canonicalTwistedIntegratedAction_hasSum_isotypic` require additional hypotheses including compact quotient and trace class in that theorem.

In particular the discrete term of the twisted trace formula is distinct from the trace on the discrete spectrum. In Mœglin–Waldspurger, vol. II, X.5.1, pp. 1203–1205, the former can also contain proper Levi contributions involving regular Weyl elements and intertwining operators. The kernel identity alone identifies neither spectral expression.
