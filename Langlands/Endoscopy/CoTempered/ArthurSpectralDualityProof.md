# Proof of the spectral duality of the two grades of a maximal reflection

The theorem `ReflectionAdjoint.arthurSpectralDuality` proves
`ReflectionAdjoint.ArthurSpectralDualityStatement` of
`Langlands.Endoscopy.CoTempered.ArthurSpectralDuality`. Assume
`ReflectionGrades B C`. Then for each of the mixed and the pure grade, the
grade $b$ of $C$ is isomorphic to the contragredient $a^\vee$ of the grade
$a$ of $B$ (`dual`), and there is an antilinear equivalence $a\to b$
(`conjugate`). The first conclusion, `B.Opposite μ C`, is
`oppositeGrade_of_reflection` applied to both pairs. The second, under
`EpsilonConjugationStatement`, is `norm_left`. The proof uses no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.

## Antilinear bijections and conjugate matrices

Let $f\colon V\to W$ be an antilinear bijection of finite-dimensional
complex vector spaces, and let $v_1,\dots,v_n$ be a basis of $V$. Then
$f(v_1),\dots,f(v_n)$ is a basis of $W$. Its coordinate map
(`conjugateCoordinates`) sends $x$ to the complex conjugates of the
coordinates of $f^{-1}(x)$, and this map is complex linear. Suppose
endomorphisms $g$ of $V$ and $g'$ of $W$ satisfy $f\circ g=g'\circ f$.
Then the matrix of $g'$ in the basis $f(v_i)$ is the entrywise conjugate of
the matrix of $g$ in the basis $v_i$. This is
`conjugateMatrices_of_antilinear`, which gives `ConjugateMatrices g g'`.
In particular $\det g'=\overline{\det g}$
(`det_eq_conj_of_conjugateMatrices`).

Let $f\colon A\to B$ be an antilinear bijection of Weil–Deligne
representations that commutes with the group actions and with the
monodromies. Then $f^{-1}$ also commutes with both. So $f$ restricts to an
antilinear bijection of the inertia-fixed monodromy kernels
$(\ker N_A)^I\to(\ker N_B)^I$ (`kernelAntilinear`), and to one of the
inertia invariants $A^I\to B^I$ (`invariantsAntilinear`). The latter maps
$(\ker N_A)^I$ onto $(\ker N_B)^I$, so it induces an antilinear bijection
of the quotients $A^I/(\ker N_A)^I\to B^I/(\ker N_B)^I$
(`quotientAntilinear`). On kernels and on quotients, these bijections
intertwine the operators induced by any element of the Weil group
(`kernelAntilinear_operator`, `quotientAntilinear_operator`).

## Conjugate Frobenius matrices and the common slope

Fix a reflected pair $a,b$ (`oppositeGrade_of_reflection`). Apply
`kernelAntilinear` to the antilinear equivalence $a\to b$ and use
`conjugateMatrices_of_antilinear`. This gives conjugate matrices for
geometric Frobenius on the inertia-fixed monodromy kernels.

For the slope, write $\epsilon_a(s)$ for the full epsilon factor
`gradeEpsilon μ a s` of the grade, which includes the monodromy correction,
and let $q>1$ be the residue cardinality. By the Library's
`conditionalEpsilonValue_monomial` (Tate (3.4.5)) there are integers
$m_a,m_b$ with
$$
\epsilon_a(s)=\epsilon_a(0)\,q^{-m_as},\qquad
\epsilon_b(s)=\epsilon_b(0)\,q^{-m_bs}
$$
(`gradeEpsilon_monomial`). Since $b\cong a^\vee$, the Library's product
formula `weilDeligneProduct` makes $\epsilon_a(s)\,\epsilon_b(1-s)$ a
constant $D$ (`gradeEpsilon_product`). Evaluate at $s=0$ and at $s=1$:
$$
\epsilon_a(0)\epsilon_b(0)\,q^{-m_b}=D=\epsilon_a(0)\epsilon_b(0)\,q^{-m_a}.
$$
The epsilon values are units, so $q^{-m_a}=q^{-m_b}$. Since $q>1$, this
gives $m_a=m_b=:m$ (`spectralPoint_one_zpow_injective`). A function of the
form $f(s)=f(0)q^{-ms}$ satisfies
$f(1/2+z)=f(1/2)\exp(-m\log q\cdot z)$ (`exp_slope_of_monomial`). So the
real number $c=-m\log q$ is a common slope: `HasSlope μ a c` and
`HasSlope μ b c` hold. Together with the conjugate matrices this is
`OppositeGrade μ a b`.

## Unit modulus of the centered root numbers

Assume `EpsilonConjugationStatement`. Then for each reflected pair $a,b$
the value $\epsilon_a(1/2)$ satisfies
$\epsilon_a(1/2)\,\overline{\epsilon_a(1/2)}=1$
(`gradeEpsilon_half_mul_conj`). By definition
$\epsilon_a(1/2)=\varepsilon(a,\psi,\mu,1/2)\,Q_a(1/2)$. The first factor
is the value of Deligne's constant on the class of the underlying
representation of the Weil group. The second is the monodromy correction
`quotientValue`, the determinant of
$-q^{-s}\,\mathrm{Frob}$ on $a^I/(\ker N_a)^I$ (`quotientValue_det`). The
proof uses four facts:

1. The conjugation law at $s=1/2$, applied to the antilinear equivalence
   $a\to b$, gives
   $\overline{\varepsilon(a,\psi,\mu,1/2)}=\varepsilon(b,\psi^{-1},\mu,1/2)$.
2. The Library's `constant_mul_opposite_dual` gives
   $\varepsilon(x,\psi,\mu,1/2)\,\varepsilon(x^\vee,\psi^{-1},\mu,1/2)=1$
   for the class $x$ of $a$. Its dual class $x^\vee$ is the class of $b$,
   because $b\cong a^\vee$.
3. The Library's `quotientValue_mul_dual` at $s=1/2$, together with
   `quotientValue_eq_of_equiv` for $b\cong a^\vee$, gives
   $Q_a(1/2)\,Q_b(1/2)=1$.
4. At $s=1/2$ the scalar $q^{-1/2}$ is real. So
   `quotientAntilinear` and `det_eq_conj_of_conjugateMatrices` give
   $\overline{Q_a(1/2)}=Q_b(1/2)$ (`quotientValue_half_conj`).

Multiplying these out gives the claim (`mul_conj_eq_one_of`), hence
$|\epsilon_a(1/2)|=1$ (`norm_eq_one_of_mul_conj`).

The Weyl constant `weylLambda μ I` is a product of Langlands induction
constants $\lambda(E/F,\psi)$ (`fieldLambda`), one for each field of
`I.sl`, and of quotients $\lambda(E_2/F,\psi)^2/\lambda(E_1/F,\psi)$, one for each
pair of `I.su`. By the Library's `lambdaPowers`, each `fieldLambda` satisfies
$\lambda^4=1$ (`fieldLambda_pow_four`). The fourth roots of unity form a
subgroup of $\mathbb C^\times$, so `weylLambda μ I ^ 4 = 1`
(`weylLambda_pow_four`) and $|\texttt{weylLambda}\ \mu\ I|=1$
(`norm_weylLambda`). This step needs no hypothesis on the grades.

Finally, at $z=0$ the centered forward factor is
$$
\texttt{B.left}\ \mu\ I\ 0=\lambda^{-1}\,
\epsilon_{\mathrm{mixed}}(1/2)\,\epsilon_{\mathrm{pure}}(1/2)
$$
(`left_zero_eq`). All three factors have modulus one, so
$\|\texttt{B.left}\ \mu\ I\ 0\|=1$ (`norm_left`).
