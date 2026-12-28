# The normalized induction integral on a point orbit

Induction is dual to the constant term in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.1,
pp. 119–120. The expansion in II.1.7, pp. 199–203, uses the induced
orbit. This module derives the absolutely convergent integral needed
by `OrbitConcentration` from the parabolic formula on tests and the
source point measure. It uses `ParabolicChart.constantTest` with the
measure and right conjugation conventions of `ParabolicIntegral`.

## Coordinates and normalization

Let $L$ present a point distribution $\gamma$ at $x$ of the source
orbital space $O$. Write $a$ for the variable of its left quotient,
$m$ for the image under `L.e` of a representative of $a$,
$y(a)=m^{-1}\cdot x$ and $c(a)=\omega_O(m)$. These functions are
`atPoint` and `multiplier`. The quotient subgroup fixes $x$. Relevance
of $x$ makes the source character trivial on its stabilizer. Both
functions therefore descend continuously from the acting group.

For a parabolic chart $P$ with twisted inclusion $j$, radical $U$,
compact subgroup $K$ and square root of the modulus $r$, the functions
`inducedPoint` and `inducedWeight` are
$$
  z(a,u,k)=k^{-1} j(y(a))u k,\qquad
  w(a,u,k)=\omega(k)r(y(a))c(a).
$$
Here $\omega$ is the character used for the ambient constant term.
Assume the quotient test map $N$ agrees with that normalized constant
term on Schwartz–Bruhat tests. Then `concentrated` uses the formula
$$
  (N^*\gamma)(Q.\mathrm{test}(f))
   = \int f(z(a,u,k))w(a,u,k)\,L.\mathrm{scale}\,
       d(\nu_L\otimes(du\otimes dk)).
$$
Thus the source scale occurs once. The radical and compact measures
are exactly those in the test formula. The proof takes the test
identity in the chosen frames as input.

## Convergence

The ambient group is Hausdorff and second countable with its Borel
structure. Its character is continuous in complex coordinates and
has modulus one on $K$. The quotient, radical and compact measures in
the formula are s-finite. The source point integral satisfies `Descends`.

`inner_integral` evaluates the inner two variables using the constant
term. For absolute convergence, replace $f$ by the complex-valued
test $|f|$ and the ambient character by the trivial character.
`inner_norm` identifies the inner integral of the norm with the norm
of the source integrand on this test. Nonnegativity of the real
integral justifies moving the norm. The source convergence hypothesis
and `integrable_prod_iff` give `integrable_induced`. Fubini's theorem
then proves the formula above. Almost everywhere membership of $z$
in a chosen set $V$ gives `Q.Concentrated (N.induce γ) V`. Determining
the contributing orbits is a separate geometric question.
