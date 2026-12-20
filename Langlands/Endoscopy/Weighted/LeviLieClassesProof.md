# Rational Lie classes under a Levi inclusion

`Langlands.Endoscopy.Weighted.leviLieClasses` proves
[`LeviLieClassesStatement`](LeviLieClasses.md). Let $K$ be an algebraic
closure of a field $F$ of characteristic zero, with Galois group $\Gamma$.
Let $G$ be connected reductive and let $i:R\to G$ represent the centralizer
of a split subtorus $a:A\to G$. Both groups are affine and locally of
finite type over $F$. Put $Y=di(x)$ for $x\in\mathfrak r(F)$ and assume
that a maximal torus $j:S\to G$ represents the full centralizer $C$ of $Y$.

## The stabilizer

The dual-number point of $Y$ factors through $i$, so $Y$ belongs to the Lie
algebra of the centralizer of $A$. By the
[torus centralizer criterion](../../GroupScheme/Lie/TorusElementCentralizer.md),
$A$ therefore fixes $Y$. In `centralizer_le` the inclusion of $A$ in $C$
gives a factorization of $a$ through $j$. Since $S$ is commutative,
[`range_le_torusCentralizer_of_factor`](../../GroupScheme/Rational/MaximalSplitTorusCentralizer.md)
shows that $C$ centralizes $A$ on every test scheme. This step uses only
commutativity of the group representing $C$.

On rational sections,
[`stabilizer_eq_elementCentralizer`](RationalLieStabilizer.md) now gives
$T=\operatorname{Stab}_{G(F)}(Y)\subseteq i(R(F))$. For $m\in R(F)$,
`GeometricLie.target_smul` gives
$di(\operatorname{Ad}(m)x)=\operatorname{Ad}(i(m))Y$. Monicity of $i$
gives injectivity on dual-number points, hence injectivity of $di$ by
`Lie.targetMapLinear_injective`. Thus $i(F)^{-1}(T)$ is exactly the
stabilizer of $x$.

## The class map

Choose a [cocharacter](../../GroupScheme/Rational/SplitTorusCentralizerReduction.md)
$\chi$ of $G$ through $A$ with $Z_G(\chi)=Z_G(A)$. Write $H$ for
`leviPoints K χ`, the image of $R(K)$ in $G(K)$, and $Y_K$ for the extension
of $Y$. By `Lie.mem_elementCentralizer_adjoint_iff` the geometric stabilizer
of $Y_K$ is $C(K)$, hence lies in $H$. The coefficient and adjoint actions
on $\mathfrak g(K)$ are compatible, and $Y_K$ is fixed by $\Gamma$.
Consequently [`leviRationalClasses`](LeviRationalClassesProof.md) gives the
bijection

$$
H^\Gamma\backslash (H\cdot Y_K)^\Gamma
\longrightarrow G(K)^\Gamma\backslash (G(K)\cdot Y_K)^\Gamma.
$$

## Transporting representatives

The differential commutes with coefficient extension and intertwines the
geometric adjoint actions. Thus `image_orbit` sends every rational $z$ in
the geometric orbit of $x$ to a vector whose extension lies in $H\cdot Y_K$.
For both groups, [`GeometricLie.extend_mem_orbit_iff`](LieRationalCancellation.md)
identifies rational conjugacy with conjugacy of extensions by fixed group
points.

* **Coverage.** Surjectivity gives, for any rational ambient class, a
  representative $p\in(H\cdot Y_K)^\Gamma$. In `lift_vector` lift a
  conjugator for $p$ to $s\in R(K)$ and set $v=\operatorname{Ad}(s)x_K$.
  Then $di_K(v)=p$. For every $\sigma\in\Gamma$, coefficient naturality
  gives $di_K(\sigma v)=p$, so injectivity gives $\sigma v=v$.
  [`GeometricLie.fixedEquiv`](GeometricLie.md) descends $v$ to a rational
  $z$ in the geometric orbit of $x$. Thus `cover_orbit` realizes the given
  ambient class by $di(z)$. Taking the representative $X_l$ of the
  $R(F)$-orbit of $z$ gives the same ambient class by equivariance.
* **Separation.** If $di(X_l)$ and $di(X_k)$ are rationally conjugate,
  injectivity gives equal classes on the left of the displayed bijection.
  A conjugator in $H^\Gamma$ lifts uniquely to $R(K)$. In `fixed_lift`,
  monicity of $i$ forces this lift to be fixed by $\Gamma$. Equivariance
  and injectivity of $di_K$ show that the lift conjugates the extended
  source vectors. Hence `reflect_orbit` gives rational conjugacy in $R$,
  and separation of the original representatives yields $l=k$.
