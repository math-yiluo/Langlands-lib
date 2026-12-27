# Orthogonal and inner conjugation of complex classical parameters

This module derives the change of basis formulas from the parameter relations in
`ComplexClassicalTemperedParameter`, the reflection formula of
`ComplexClassicalParameterCompatibility` and the two components described by
`ClassicalForm.epsilon_cover`. It treats conjugations on the residual classical group.

## Inner conjugation

Let $\pi$ be a unitary Hilbert representation of a topological group $G$. For a
continuous homomorphism $f(x)=gxg^{-1}$, `isUnitaryEquivalent_inner` gives the
unitary equivalence of $\pi$ with $\pi\circ f$. The operator $\pi(g)$ preserves
norms by the inner product identity and has inverse $\pi(g^{-1})$. It intertwines
the actions since $gx=f(x)g$.

`IsBCParameter.inner` and `IsEvenParameter.inner` deduce that every parameter of
$\pi$ is a parameter of this pullback. The parameter relation already implies
unitarity. In particular, an inner change of basis used to identify residual
symplectic or special orthogonal factors preserves the parameter class.

## All even orthogonal conjugations

For $a\in O_{2m+2}(\mathbb C)$, `orthogonalConj a` is the continuous homomorphism
$x\mapsto axa^{-1}$ of the special orthogonal group in the split model. The proof
uses normalization of the special subgroup. `orthogonalConj_mul` gives composition,
`orthogonalConj_special` evaluates the restriction to special matrices and
`orthogonalConj_epsilon` identifies the action of the middle reflection with
`evenReflect` using `outerReflection_eq_reflection`.

Given `EvenReflectionStatement m`, `IsEvenParameter.orthogonal` shows that if
$\phi$ is a parameter of $\pi$, then $\operatorname{Ad}(a)\circ\phi$ is a parameter
of $\pi\circ\operatorname{Ad}(a)$. This includes $m=0$. For $a=g$ special,
apply inner invariance and then conjugate the parameter by $g$. Otherwise write
$a=\epsilon g$ for the middle reflection $\epsilon$ and a special $g$.
`pullback_eq_iterated` identifies the pullback with the pullback of the reflected
representation by $\operatorname{Ad}(g)$. Apply the reflection theorem, inner
invariance and finally special conjugation by $\epsilon g\epsilon^{-1}$, giving
exactly $a\phi(z)a^{-1}$ on the dual side. This statement concerns pullback of a
representation of the connected group and assumes the principal series reflection
identity. It makes no choice of extension to the full orthogonal group.
