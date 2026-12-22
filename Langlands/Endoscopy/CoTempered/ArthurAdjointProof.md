# Proof of the scalar conjugation law

`ReflectionAdjoint.arthurAdjoint` proves `ArthurAdjointStatement` from
`Langlands.Endoscopy.CoTempered.ArthurAdjoint`. The proof is a direct
calculation from the two independent comparisons in `OppositeGrade`: the
conjugate Frobenius matrices and the common real epsilon exponent.

## Conjugation of the grade factors

For the Frobenius operators $f,g$ on the two inertia-fixed monodromy kernels,
choose the bases given by `ConjugateMatrices`. In these bases the matrix of
$1-\bar z g$ is the entrywise conjugate of the matrix of $1-zf$. Since the
determinant commutes with a ring homomorphism, `conj_det` gives
$\overline{\det(1-zf)}=\det(1-\bar z g)$. `conj_spectral` evaluates the Euler
polynomial at $\exp(-z\log q)=q^{-z}$ and takes reciprocals. As $\log q$ is
real, this gives $\overline{L_a(z)}=L_b(\bar z)$ (`gradeL_conj`).

For a common real exponent $c$, `delta_exp` applies `HasSlope` at $z$ and at
$z-1/2$ and writes each quotient as
$$
  \delta_a(z)=\epsilon_a(z)/\epsilon_a(1/2+z)=\exp(c(z-1/2))/\exp(cz).
$$
The cancelled value $\epsilon_a(1/2)$ is a unit. Since $c$ is real,
conjugation takes $\delta_a(z)$ to $\delta_b(\bar z)$. Combining both comparisons gives
$\overline{r_a(z)}=r_b(\bar z)$ for the factor `gradeFactor` of a single grade
(`grade_conj`). Multiplying the identities for the two grades, at $s$ and $2s$,
gives $\overline{r_{Q|P}(s)}=$ `C.factor` $(\bar s)$ (`block_conj`). By
definition this is `C.oppositeFactor` at $-\bar s$, which proves the first
same-Levi assertion.

## The same-Levi and Weyl multipliers

`grade_inv` expands the inverse of a grade factor as
$\epsilon_a(z)L_a(1+z)L_a(z)^{-1}/\epsilon_a(1/2+z)$. The product over the two
grades at $s$ and $2s$ is therefore $H_B(s)/E_B(s)$, which is
`arthurSameLevi` (`block_inv`). Here `two_grades` and `half_value` unfold
`twoGrades` and `halfValue` grade by grade. With total inversion, this step
only rearranges inverses. It needs no cancellation of a possibly vanishing
Euler value. Multiplying by $k_B=\lambda(w)^{-1}E_B$ (`arthurLeft`) cancels the
unit $E_B$. This identifies the product with `gradedMultiplier`
(`block_mul`), which proves the third same-Levi assertion.

## The actual normalizers

The slope hypotheses also give (`left_shift`)
$$
 k_B(s)=k_B(0)\exp(c_1s)\exp(c_2\,2s),
$$
and the block $C$ has the same two real exponents $c_1,c_2$. By
`left_conj`, unit norm makes $\overline{k_B(0)}$ a right inverse of
$k_B(0)$, and the hypothesis $\zeta k_C(0)k_B(0)=1$ makes $\zeta k_C(0)$ a
left inverse. Hence $\overline{k_B(0)}=\zeta k_C(0)$ and
$\overline{k_B(s)}=\zeta k_C(\bar s)$.

For $s\in A$, the forward hypothesis rewrites $e(s)r(s)^{-1}$ as
`B.multiplier` $(s)$. The point $-\bar s$ lies in $-\bar A$, and the reverse
hypothesis there rewrites $r'(-\bar s)^{-1}$ as
$\zeta\,$`C.multiplier` $(\bar s)$. By `block_mul` both multipliers factor as
a left scalar times an inverse block factor. Conjugating the first
factorization with `block_conj` and `left_conj` gives the second, which proves
$\overline{e(s)r(s)^{-1}}=r'(-\bar s)^{-1}$.
