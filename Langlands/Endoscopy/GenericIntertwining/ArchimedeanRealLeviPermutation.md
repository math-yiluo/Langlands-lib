# Real symplectic and orthogonal Levi parameters under signed block changes

`RealLevi.permuteBC` and `RealLevi.permuteEven` pull a Hilbert
representation back from one real Levi chart to another, then twist it.
The charts have a width-preserving bijection $p$ of their general linear
blocks and equal residual ranks. In target block $j$ the substitution
is the identity or inverse transpose according to `dual j`, and the
character is the imaginary determinant power with exponent $i t_j$.
The residual group is fixed. This includes the residual special
orthogonal plane in the even case.

For an assigned source parameter, `IsBCLeviParameter.permute` and
`IsEvenLeviParameter.permute` produce an assigned bounded target parameter
and exhibit both assemblies. `IsSignedImage` describes their general
linear coordinates. If $A$ is the source Weil matrix at $g$ transported
to the width of block $j$ via $p$, the target matrix is

$$
 |g|^{i t_j}\begin{cases}
 {}^t(A^{-1}) & \text{if the block is dualized},\\
 A & \text{otherwise}.
 \end{cases}
$$

Here the scalar is `realWeilPower`. The residual parameter is carried
across the rank equality by `ClassicalForm.rankParameter`.

These are consequences of the block description of Levi parameters and
twists in AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, §§1.7 and 2.5. The proof opens the assigned
parameter to obtain its Hilbert factors. `residual_rank_change` reduces
the rank equality to reflexivity, giving the identity isometric
intertwiner over `rankPullback` and preserving the residual correspondence
and temperedness. `IsHilbertBlockModel.permuteReal` supplies the new
Hilbert realization and general linear parameters with the displayed
matrix identity. The proof applies `bcAssembly` or `realEvenAssembly`
and uses boundedness of the assignment. The substitutions are specified
on product coordinates. No realization by an ambient normalizer element
is assumed or asserted.
