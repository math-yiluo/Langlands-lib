# Differentiable representatives of moving flags

`regularFlagLift` proves `RegularFlagLiftStatement`. The proof uses `regularCartanLift` and `adjointFlagSections`.

For $a=xgx^{-1}$ and $z$ near $a$, apply the exponential conjugation coordinates to $c(z)=x^{-1}zx$. Thus $z=y(z)d(z)y(z)^{-1}$, where
$$
y(z)=x\exp X(c(z)),\qquad d(z)=g\exp Y(c(z)).
$$
The second factor belongs to the Cartan subgroup since it fixes the Cartan pointwise and the norm-one group is the whole group. The coordinates $X,Y$ vanish at $g$, so $d(a)=g$.

The complex adjoint of $y(z)$ is differentiable of class $C^1$ at $a$ as an endomorphism. Indeed the adjoint of an exponential is the exponential of the complexified Lie adjoint, and the endomorphism exponential is analytic. Inner type places the adjoint in the group of automorphisms fixing the center. The inclusion of units into the endomorphism algebra is an embedding, so continuity also holds with values in this subgroup.

Apply the finite flag sections at $\operatorname{Ad}(y(a))$. Their coordinate composed with $\operatorname{Ad}(y(z))$ gives $U$, and their factorization gives $\operatorname{Ad}(y(z))=k\exp(U(z))p$ near $a$. Substitution in the conjugation identity proves the claim with the same finite set of frames and compact set of base values as for the original sections.
