# Tensor slices for a regular Weyl operator

`ArthurTensorStatement` applies the comparison of regular values in
`ArthurComparisonStatement` to a tensor slice. It gives the inner reflection
identity used in the staged form of the scalar relation.

An `ArthurAction` identifies a space $U$ with a space of normalized induced
sections by a linear equivalence. Under this equivalence the operator $A$ is
the normalized operator of a Weyl lift followed pointwise by an extension
on the inducing carrier. The data include a regular Arthur section and its
left translation scalar. Write $E_x$ for evaluation at $x$ in this model.
Use primed notation for a second such realization of an operator $B$ on $U'$.

At a point $x$ of the first group, `TensorSlice` describes a linear map
$T:U\to W\otimes U'$. For a homomorphism $j$ from the second group to the
first it requires

$$
 E_{j(y)x} f = \delta(y)e((1\otimes E'_y)T(f)).
$$

Here $e$ identifies the inducing carriers, and the nonzero weight $\delta$
is unchanged under $y\mapsto (w')^{-1}v'y$ for a radical element $v'$.
Each such element maps into the first radical by $j$. The map on Weyl
quotients and the two normalizations satisfy `MatchesWeyl`.
The relation $w^{-1}=p j((w')^{-1})$ allows a fixed parabolic correction.
The first height at $p j(y)x$ differs from the second height at $y$ by a
constant. Inserting any fixed vector in $W$ through $e$ is equivariant
along a continuous map of the Levis. Finally the first extension after the
normalized inducing action of $p$ corresponds on pure tensors to the
second extension on the moving factor.

Under these hypotheses the conclusion is $T(Af)=(1\otimes B)T(f)$.
The statement concerns one slice and does not require a finite-dimensional
fixed factor or families of intertwining operators off the regular point.
