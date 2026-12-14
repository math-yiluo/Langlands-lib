# The invariant weight on a compact Cartan

`RealReductiveGroup.exists_compactCartanWeight` supplies a local comparison
for the identity limit in Wallach, *Real Reductive Groups I* (1988),
§7.6.1, pp. 254–255. For a connected group of inner type with $G={}^0G$,
let $L$ enumerate a positive system $\Delta$ of a compact Cartan $\mathfrak t$
without repetitions. The theorem gives
$2|L|+\operatorname{rank}\mathfrak g=\dim_{\mathbb R}\mathfrak g$ and a
smooth invariant complex weight $W$ on the entire Lie algebra with $W(0)=1$.
For $X$ sufficiently close to zero in $\mathfrak t$ with $\exp X$ regular,

$$
 W(X)|D(\exp X)|=
 \kappa\biggl(\prod_{\alpha\in L}\operatorname{Im}\alpha(X)\biggr)
 e^{\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)})
$$

for some nonzero constant $\kappa$. Here $D$ is `weylDiscriminant`.
The proof constructs $\kappa=(i^{-1})^{|L|}$.

## Determinant and root spaces

The auxiliary definition `adjointExpDensity` is the real determinant of
$B(\operatorname{ad} X)$, where $B(T)=\int_0^1 e^{tT}\,dt$ is
`Langlands.Analysis.expDifferenceFactor`. Smoothness follows from smoothness
of this integral factor and of the determinant. The group adjoint action
conjugates the integrand, so the determinant is invariant. It equals one at zero.

On the complexified Lie algebra, `complexAdjoint_exp_eq_weight_smul`
computes the integrand on the $\alpha$-space. Applying complex linear
functionals and commuting integration with real linear maps gives the
scalar $B(\alpha(X))$ for the integral. The proof uses the signed root
indexing of `CartanWeylDiscriminant` to collect bases of all the weight
spaces. Each nonzero root has multiplicity one, while the zero weight has
dimension equal to the rank. Counting the basis gives the dimension
identity. Taking the determinant in this basis gives
$\prod_{\alpha\in\Delta}B(\alpha(X))B(-\alpha(X))$.

## Selecting the square root

For $H(z)=B(z)e^{-z/2}$ the scalar identity $zB(z)=e^z-1$ yields
$H(z)^2=B(z)B(-z)$, with the value at zero handled separately.
A smooth bump around one replaces the real argument $x$ of the square
root by $1+b(x)(x-1)>0$, equal to $x$ close to one. The reciprocal of
the resulting smooth square root composed with `adjointExpDensity` gives
$W$. Close to zero the modified square root and $\prod H(\alpha(X))$
have equal squares. Their sum is nonzero there by continuity and their
common value one at zero, so they agree.

Finally `CuspidalWeyl.factor_disc` expresses the absolute discriminant as
the product of two factors from opposite roots. For imaginary $z$ one has
$1-e^z=H(z)i^{-1}\operatorname{Im}(z)e^{z/2}$. Applying this identity to
one of the two factors cancels the reciprocal square root and gives the
claimed formula. No division by a root value is needed in this last step.
