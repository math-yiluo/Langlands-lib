# Uniqueness and separation of constants in logarithmic germs

`Langlands.Endoscopy.Weighted.LogGerm.LogGermRigidityStatement` joins
three assertions on a split torus over a nonarchimedean local field of
characteristic zero. They supply the two rigidity hypotheses of
`LogGerm.ConstantExtractionStatement`.

The mathematical source is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
II.1.2 p. 187, II.3.1 pp. 276–278 and II.4.6 pp. 306–307
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
These statements give coordinate versions of uniqueness modulo a
power-saving error and separation of constants. They use the products,
admissible domains and generic equality of `LogGerm`.

## Radial uniqueness

For finitely many coordinates put $R(a)=\sum_i |a_i-1|$, with the
residue-normalized absolute value. `RadialUniquenessStatement` asserts
`IsRadius R` and uniqueness for any radius $d$ bounded near the identity
by a positive multiple of $R$. In particular, if a logarithmic germ
satisfies a power-saving bound on each admissible domain, then it vanishes
near one wherever every listed character has value different from one.
The domain parameter can be arbitrarily small and the bound may depend on
it. Comparison with the radius in exponential coordinates is a separate
hypothesis when that radius is used.

The rationale is to fix a sufficiently close generic $a$ and pass to
$a^{p^k}$ for the residue prime $p$. Near one the geometric sum for the
$p$-th power has absolute value $|p|$. Hence coordinate distances and
root distances to one scale by the same factor. The orbit stays in one
admissible domain whose parameter may depend on $a$. Applying the same
observation to the square of a character handles the difference between
its value and its inverse, even at $p=2$, after shrinking the neighborhood.
The logarithms are affine in $k$, so the logarithmic representative gives
a polynomial tending to zero. Evaluating that polynomial at zero recovers
the value at the starting point.

## Root coordinates and the constant term

`SmallRootCoordinates S` requires a rationally independent list of integral
characters $\Delta_j$ in which every member of $S$ has a nonzero vector
of integral coefficients of absolute value at most six. This is an explicit
hypothesis motivated by simple root coordinates in II.4.6. Its verification
for a particular family of relative roots is separate.

For $p>5$, `RootArcStatement` asks for a sequence tending to one, eventually
generic, on which each root logarithm is exactly a real multiple of $k$.
The zero intercept is important. One construction suggested by the
coordinate condition is to take integral cocharacters $\lambda_j$ with
$\langle\Delta_i,\lambda_j\rangle=D\delta_{ij}$ for a common positive
integer $D$, by clearing denominators in rational dual vectors. For large
$k$ use the product of $\lambda_j(1+t^{j+1}/D)$ with $t=p^k$ and indices
starting at zero. In a character with coefficients $c_j$, the first
nonzero coefficient dominates. For that factor the leading term is
$c_jt^{j+1}$, of absolute value $|t|^{j+1}$. Every nonzero coefficient
is a unit and so is two. This argument allows denominators divisible by
$p$ since the sequence only needs the formula eventually.

`ConstantSeparationStatement` asserts that a constant generically equal to
a linear combination of positive-length products must be zero under the
same hypotheses. On the proposed sequence each such product gives a
polynomial with zero constant term. This explains the variant of the
II.4.6 argument via a single sequence and avoids any claim of independence
of distinct products as germs.
