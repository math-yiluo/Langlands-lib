# Linearizing the subgroup character

`subgroupCharacterDifferential` begins with all \(X\) whose entire
one-parameter subgroup lies in \(U\). These vectors are closed under
scaling by reparametrization. To prove closure under addition, embed
the group into the ambient algebra and use the product limit
\[
 \left(\exp(tX/n)\exp(tY/n)\right)^n\longrightarrow \exp(t(X+Y)).
\]
Each term belongs to \(U\), so closedness gives the assertion.

On each of these paths the character is a continuous multiplicative
function of the additive parameter. `exists_exp_of_continuous_add_mul`
gives its complex exponent \(z\). The norm at parameter one forces
\(\operatorname{Re}z=0\). Write \(z=i f(X)\). Differentiation at zero
gives uniqueness of this real frequency.

Applying the character to the product limit above gives the same
sequence as the complex product limit for \(it f(X)\) and \(it f(Y)\).
Uniqueness of the limit followed by uniqueness of the frequency proves
additivity of \(f\). Reparametrization proves real homogeneity.
`LinearMap.exists_extend` extends this linear functional to the
ambient algebra.

Conjugating the path of \(Y\) by \(\exp(sX)\) gives the path of
\(\operatorname{Ad}(\exp(sX))Y\). Both have the same character values,
so \(s\mapsto f(\operatorname{Ad}(\exp(sX))Y)\) is constant. Its
derivative at zero is \(f([X,Y])\) by the adjoint derivative formula
and continuity of the linear extension. This proves the bracket claim.
