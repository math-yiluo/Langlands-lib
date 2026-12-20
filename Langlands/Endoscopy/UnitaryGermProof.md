# Analytic extension and inversion on a complex line

`Langlands.Endoscopy.UnitaryGerm.specialization` proves `SpecializationStatement`. It works with the two fixed spaces and the pointwise hypotheses of `UnitaryGerm`. The argument uses the imaginary axis to exclude poles and identify the products. Analytic extension itself is on the complex line.

## Getting a bound from pointwise adjunction

Fix $x\in V$. On a punctured neighborhood of zero, the image $R(z)x$ stays in a finite-dimensional subspace $U\subset W$. Choose a basis $b_i$ of $U$ and extend its coordinate functionals to algebraic linear functionals $c_i$ on $W$. The lemma `finite_expansion` gives

$$R(z)x=\sum_i c_i(R(z)x)b_i.$$

The filter `axis` is nontrivial and lies below the punctured complex neighborhood filter. The expansion thus holds eventually on the axis. By `AxisLaws.diagonal` we can use the adjunction identities for the finitely many pairs $(x,b_i)$ on one common neighborhood there. For each such parameter, the linear functionals $B(R(z)x,\cdot)$ and $A(x,S(z)\cdot)$ agree on the expansion, so

$$B(R(z)x,R(z)x)=A(x,S(z)R(z)x)=A(x,x).$$

This uses the product identity only at $x$. Conjugate symmetry gives `AxisLaws.symm`, so the argument also works with $R$ and $S$ exchanged.

## Removing poles and constructing a linear value

For a functional $\ell$ on $W$, its restriction to $U$ is continuous for the norm induced by $B$. Thus $|\ell(R(z)x)|$ is bounded by the operator norm of this restriction times $\sqrt{\operatorname{Re}A(x,x)}$ where the diagonal identity holds sufficiently near zero. These parameters occur frequently in the punctured complex neighborhood filter. A negative meromorphic order would force the absolute value to tend to infinity throughout that filter. This contradiction proves `no_pole`, using Mathlib's characterization of finite limits by nonnegative meromorphic order.

Apply this to each $c_i$. Their limits $a_i$ give a vector $y_x=\sum_i a_i b_i$ such that every $\ell(R(z)x)$ tends to $\ell(y_x)$ by the finite expansion. Uniqueness of scalar limits and separation by the algebraic dual give additivity and homogeneity of $r:x\mapsto y_x$. Nonnegative meromorphic order supplies an analytic germ for each coefficient. By uniqueness of its limit the germ takes the value $\ell(r x)$ at zero. This proves `exists_value`. Write $s$ for the corresponding value of $S$.

## Specializing the products

For any functional $m$ on $V$, expand $m(S(z)R(z)x)$ as the sum of $c_i(R(z)x)m(S(z)b_i)$. Each factor has a limit. The limit of the sum equals $m(s(r x))$, as can be seen by using the same expansion with the fixed functional $m\circ s$ on $W$. This is `Value.limit_comp`. The product on the axis also gives the value $m(x)$ frequently, hence $s(r x)=x$ by separation. Interchanging the families proves the other inverse law. The equivalence with underlying maps $r,s$ has the required coefficient germs.

## Assigned values and composition

Under `Continued` and `LocallyFinite`, `regular_bijective` identifies the specified central maps with $r,s$ by testing their limits. Each assigned coefficient then agrees with its analytic germ on a full neighborhood, including zero. Both families are `Regular`, the central maps are two-sided inverses, and the forward map at zero is bijective.

`Regular.comp` expands the inner family on a full neighborhood using `LocallyFinite`. Each coefficient of the composition is a finite sum of products of analytic coefficients. If the outer family is locally finite too, `LocallyFinite.comp` bounds the image by the sum of the finitely many subspaces obtained for the basis vectors. Both lemmas apply to maps through a third complex space and require no inner products.
