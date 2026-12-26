# Proof of the archimedean change of conventions

`Langlands.Endoscopy.Transfer.Archimedean.conventions` proves [ConventionsStatement](ArchimedeanConventions.md) using the explicit products and full stabilizer quotients in the archimedean definitions.

Write $b$ for the prime product before the discriminant. Its reciprocal is the renormalized product. This identity survives extension by zero, since $0^{-1}=0$ in Lean. Inverting the factor law gives the law with both characters inverted. On the matching locus the corresponding raw coefficient changes by $b^{-2}$, and off the locus both coefficients vanish.

The positive number $r=|\det|_F$ from `NormData` measures the moving torus contribution. For $d=|\operatorname{movingDet}(\operatorname{Ad}(p\alpha))|_F$, the source root is $\sqrt{d/r}$. Multiplication by $\sqrt r$ restores $\sqrt d$ by the square root formula for a quotient. The calculation leaves the auxiliary root untouched. Multiplication of either product by a scalar $e\ne 0$ scales the source sum by $e$. Scaling the auxiliary test by the same scalar multiplies every quotient integral by $e$, so cancellation gives the scalar comparison.

For compatible weights $a,v$, set $w=e/\bar e$. Use the maps

$$
Lf(x)=a(x)\overline{f(x)},\qquad Mg(y)=w\,v(y)\overline{g(y)}.
$$

Real smoothness follows from smooth multiplication, real linearity of conjugation and smooth inversion away from zero. Each inverse divides by the weight including its scalar and then conjugates. The closed support of each transformed source test lies in the original compact support. For auxiliary tests the same compact set downstairs suffices in both directions. A test $g$ for $\chi$ satisfies $g(cy)=\chi(c)^{-1}g(y)$. With the central law $v(cy)=|\chi(c)|^2v(y)$ this gives $Mg(cy)=\chi(c)\,Mg(y)$, which is the law of the test space for $\chi^{-1}$, and the same computation run backwards applies to the inverse map.

The lemma `switch_orbit` treats both sides. Inversion preserves the kernel of a character, so a failure of descent to the quotient makes both integrands zero. In the other case evaluate at the coset of $x$. The weight law cancels the inverse character and gives the conjugate of the original integrand times a constant. Pull the constant and conjugation through integration. On the source the constant is $a(p)$. On the auxiliary side the character in the integral is trivial, and rational conjugacy implies geometric conjugacy by extension of scalars. The weight is therefore $w\,v(\delta)$ for every representative in the stable sum.

On every source summand the representative belongs to the matching locus. Substituting $a(p)=v(\delta)b\bar b$ and using reality of both discriminant roots gives precisely $w\,v(\delta)$ times the conjugate of that summand. The finite sums obey the same rule, including empty sums. Cancel the common nonzero multiplier and conjugation to identify the matching equations. The measure and representative conditions remain unchanged. Surjectivity of the two maps gives both implications for existence of matching tests. With unitary characters and unitary prime product, the constant weights one satisfy all the laws.
