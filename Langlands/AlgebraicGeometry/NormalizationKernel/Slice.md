# Normalizing a unit over arbitrary coefficient rings

Let $i:A\hookrightarrow B$ be an inclusion of finite dimensional commutative
algebras over an algebraically closed field $k$. `exists_slice` projects $B$
onto $A$ along the complement in `exists_transverse_complement`. Write $p$
for this projection and $p_R,i_R$ for the maps extended to a commutative
$k$-algebra $R$. `Slice.solution` gives, for each $x\in(R\otimes_k B)^\times$,
a unique $a\in(R\otimes_k A)^\times$ with $p_R(x i_R(a))=1$.
This supplies a representative of each unit coset for the conductor square.

The endomorphism `Slice.operator` is $a\mapsto p_R(x i_R(a))$.
`det_map` proves compatibility of its determinant with scalar extension
by computing the matrix of the endomorphism on the extended basis and
mapping the coefficients. At a $k$-point the endomorphism is injective by
transversality, so its determinant is invertible. For a finite type $R$,
the same holds by testing at maximal ideals, whose residue fields are $k$.
Solve the linear equation with right hand side one. To see that the
solution is a unit, test its norm at maximal ideals, using the unit
condition `Slice.regular` on the solution at each point.

Finally apply this finite type argument to the algebra of the universal unit
from `FiniteAlgebraUnits.algebraicUniversalUnit`. Its determinant and solution
specialize along `FiniteAlgebraUnits.unitCoefficientMap` to give invertibility
of the operator and a unit solution for the original $x$. Invertibility gives
uniqueness. The argument places no reducedness or finiteness requirement on $R$.
