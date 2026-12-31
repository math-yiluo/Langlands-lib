# Haar measure and scalar normalization in radical coordinates

`compositeRadical` proves `CompositeRadicalStatement`. The proof
uses contraction for the scalar on the inner radical and a product
Haar measure for the scalar on the composite.

## Contraction

By `StageNormalization.root_mul`, $r_L(xy)=r_L(yx)$ after cancelling
the positive factor $r_L(1)$. In particular $r_L$ is invariant under
ordinary conjugation. As in `SourceChartNormalizationProof`, take an
invariant cocharacter defining the parabolic of $Q$. Its contracting
subgroup on rational points is $U_Q$. Powers of the cocharacter at
an element tending to zero under powering conjugate any given $v\in U_Q$
to a sequence converging to one. Continuity of the locally constant
$r_L$ gives $r_L(v)=r_L(1)$.

## Coordinates and left translation

The closed embedding in the chart for $L$ uses a twisted right action.
As in `SourceChartNormalizationProof`, precompose its radical coordinate
by the inverse of the adjoint action at $j_L(1)$ and translate the
output on the right by $j_L(1)^{-1}$. The resulting map is ordinary
multiplication $(m,u)\mapsto i_L(m)u$. Restrict the first variable to
$U_Q$. Normalization of $U_L$ by $i_L(M(F))$ allows either order of
the factors in `RadicalProduct`, so the restriction is a bijection onto
$U_P$. The embedding gives continuity of the inverse.

In these coordinates left multiplication by $c(v,u)$ sends
$$
 (a,b)\ \longmapsto\
 (va,\,i_L(a)^{-1}u\,i_L(a)b).
$$
The first map is a left translation and each fiber map is a left
translation depending continuously on $a$. `MeasurePreserving.skew_product`
therefore proves left invariance of the transported product measure.
The homeomorphism preserves finiteness on compact sets and positivity
on nonempty open sets, completing the Haar assertion.

## Comparing scales

The two equivariance laws for $j_L$ imply that the adjoint action
at $j_L(m)$ on $i_L(x)$ is $i_L$ of the adjoint action at $m$ on $x$.
Use $m=j_Q(n)$ and the equality of twisted point maps to express
the composite adjoint action in the product coordinates. Pushing
the product measure forward then multiplies its two scaling factors.
The chart's scaling law for $P$ also holds for this Haar measure by
`ParabolicChart.change_haar`. Uniqueness of scale gives
$$
 r_P(n)^2=r_L(j_Q(n))^2 r_Q(n)^2.
$$
Nonnegativity removes the squares.
