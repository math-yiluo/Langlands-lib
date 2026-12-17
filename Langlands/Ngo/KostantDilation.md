# Dilations of the image of the section orbit

In `Langlands.Ngo.KostantDilation`, `InImage` means that the underlying
scheme point of a Lie vector over a field extension lies in the image of
the given section orbit. The goal of `smul_image` is stability under
multiplication by any nonzero scalar over an algebraically closed field.
This lets one use openness at the lowering vector to reach a line through
an arbitrary Lie vector.

Let $m$ be the positive integer `positiveScale` of the pinning and
$\lambda$ its positive cocharacter. `scale_grade` evaluates
`principalGrade_eq_weightSpace_positiveGm` using the character of the
power map. On the scalar extension of degree $j$ the operator
$\operatorname{Ad}(\lambda(a))$ acts by $a^{mj}$.

The principal grading and the good characteristic bound give the
spanning description `ker_raise_eq_iSup` of the centralizer $C$ of the
raising vector by its homogeneous parts. Hence the action preserves the
extended span of $C$. Since the lowering vector $f$ has degree $-1$,

$$
\operatorname{Ad}(\lambda(a))\big(a^m(f+z)\big)
 = f+a^m\operatorname{Ad}(\lambda(a))z
$$

belongs to the slice whenever $z$ belongs to the extended span. Every
slice point belongs to the image by the section identity on affine tests.
Over an algebraically closed extension, a nonzero scalar is $a^m$ for a
unit $a$. By `exists_act_section_of_mem`, a geometric point over the image
is a translate of a slice point. Linearity of the adjoint action and
translation invariance of image membership (`act_image_iff`) now give the
desired stability.
