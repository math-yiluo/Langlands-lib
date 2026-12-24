# Matrix realizations for the quadratic relative Weil group

This is a deduction from the relative parameter calculation in
`QuadraticWeilParameter` and the comparison order of Langlands–Shelstad,
*On the definition of transfer factors*, §§2.6 and 3.5. The matrices use the
adjoint model in `Data.SL2EllipticTorus`.

For the quadratic extension with parameter $d$ and the relative group with
parameter $u$, write $s$ for the section equal to the chosen Weyl matrix on
the odd coset and $1$ on the even coset. Conjugation by $s(w)$ realizes
the parity action on the dual torus. For a cocycle $c$ with this action,
`relativeMatrix` forms the homomorphism

$$M_c(w)=j(c(w))^{-1}s(w).$$

The inverse comes from solving $s(w)=j(c(w))M_c(w)$. Multiplicativity
follows by moving the torus element through the section and applying the
cocycle identity. Each matrix lies in the ambient dual group. Injectivity of
$j$ follows by evaluation at the generator and injectivity of the diagonal
torus. Consequently $M_c(w)=j(t)M_a(w)j(t)^{-1}$ holds precisely when
$c(w)=a(w)(w(t)t^{-1})$, as proved in `relativeMatrix_conj_iff`.

Assume characteristic zero, `LocalClasses d` and that $u$ is a non-norm.
By `relativePair_eq_iff`, the pair of $c$ equals a given torus character
$\theta$ precisely when $M_c$ is a single torus conjugate of the matrix
homomorphism of `relativeParameter d u θ`. For inverse restriction of
χ-data, the latter is `relativeChiMatrix` and has the formula
$\operatorname{torus}(\chi(w.\mathrm{left})^2)s(w)$ by
`relativeChiMatrix_apply` and `chiValue_eq`.

For `SL2.IsChoice` on the relative group with the unit lifts, both
index-two kernels agree. Thus `sectionH_relative` identifies the sections.
`relativePair_ambient_iff` uses `SL2.cocycleLaw` and `relativeChoice_act` to
apply the criterion to any LS comparison cocycle, with its ambient matrix
part `SL2.ambientPartHom`. These are algebraic homomorphisms of abstract
groups. No continuity of the parameter is asserted.
