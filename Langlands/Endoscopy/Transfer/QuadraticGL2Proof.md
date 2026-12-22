# Computing the quadratic transfer value on GL₂

`Langlands.Endoscopy.Transfer.QuadraticGL2.quadraticGL2` proves [QuadraticGL2Statement](QuadraticGL2.md). The calculation uses the regular nonsplit factor and the character on the full quotient in Labesse–Langlands, *L-indistinguishability for SL(2)*, §2, pp. 729–731 (PDF pp. 4–6, `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256 `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`).

## Norms and conjugacy

Over a nonarchimedean local field the quadratic involution supplies the Galois instance for `LocalClassField.index_range_norm_eq_two`. Over $\mathbb R$, a nonsquare $d$ is negative. The norm $u^2-dv^2$ cannot be $-1$, and every positive real number is the norm of its real square root. Multiplication by $-1$ therefore gives the other coset. Surjectivity of determinant gives a matrix outside the kernel of the character. Squaring the two possible values gives one.

The basis permutation gives `mulRep_val` and the two-by-two determinant gives `det_mulRep`. For $z=a+b\eta$ with $b\ne0$ the second row of the commutation equation forces the diagonal entries of the commuting matrix to agree and its upper right entry to be $d$ times its lower left entry. Its nonzero determinant makes the corresponding quadratic element a unit. Conversely, multiplication operators commute. The determinant formula now shows that the character kills this centralizer. On norm-one elements the same matrix gives `llEmbed`, and the denominator $v(N_{E/F}(z))^{1/2}=v(1)^{1/2}$ of `discr` is one, so `llWeight` reduces to `llFactor`.

Trace and determinant are conjugacy invariants. Conversely, given $x$ of trace $2a$ and determinant $a^2-db^2$, the entry $x_{10}$ is nonzero. Otherwise $d=((x_{00}-a)/b)^2$. The matrix with columns $b e_0$ and $(x-aI)e_0$ is invertible and intertwines $y=\operatorname{mulRep}(z)$ and $x$ by those two scalar equations. Its inverse gives the required conjugator in the convention $g^{-1}yg=x$.

## The quotient integrand

For this last equation, eliminate $x_{00}$ from the first column of $gx=yg$. The result is
$$
 x_{10}\det(g)=b\,N_{E/F}(g_{00}+g_{10}\eta).
$$
The first column of $g$ cannot vanish. The sign of the norm is therefore one. The proof obtains multiplicativity of `normWeight` on nonzero scalars from surjectivity of determinant and multiplicativity of `detTwist`, then uses the square-one identity to treat division. This gives `lowerLeft_sign`.

On each representative of the left quotient, `weightedOrbit` with the trivial character and `entryWeight d f` is $\kappa(b)$ times `weightedOrbit` with the determinant character and $f$. Both characters kill the full stabilizer. Pull the constant through the integral and use $\kappa(b/b_0)=\kappa(b)\kappa(b_0)$ for the reference coefficient $b_0\ne0$. This proves the equality with the same quotient measure and unnormalized integrals. It uses no convergence hypothesis because the constant-multiple identity holds for the total Bochner integral.
