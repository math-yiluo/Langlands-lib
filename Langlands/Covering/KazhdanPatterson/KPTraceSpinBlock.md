# Adjoining a fixed first coordinate to a spin rotation

The homomorphism `realSpinBlock` from the Euclidean spin group in dimension
$k$ to that in dimension $k+1$ is continuous. Its projection sends $R$ to
$\operatorname{diag}(1,R)$, called `realBlock R`. Its Clifford unit is the
image of the original unit under the algebra map induced by `realSpinCons`,
the isometric inclusion $v\mapsto (0,v)$. These facts include $k=0$.

This construction is useful when adjoining a top row to a lower block $T$.
Write $B(a,w,T)$ for `realExtendRow a w T`. For a singular value
decomposition $T=L\operatorname{diag}(d)R^t$, `RealSingularFrames.extendRow`
gives

$$
 B(a,Rw,T)=\operatorname{diag}(1,L)\,B(a,w,\operatorname{diag}(d))\,
             \operatorname{diag}(1,R)^t.
$$

The proof multiplies blocks entrywise, splitting each index sum at zero.
It also establishes the determinant, transpose, product and continuity
formulas for `realBlock`.

The spin construction uses the defining conditions on the pair consisting of
a Clifford unit and its vector action. Clifford algebra induction proves that
isometric inclusions preserve grade involution and reversion. For the inclusion
$i$ induced by `realSpinCons`, the first basis vector $e_0$ satisfies
$e_0 i(x)=i(\operatorname{involute}(x)) e_0$. This follows by the same
induction, since orthogonality gives anticommutation with each included vector.
Thus $i(x)$ commutes with $e_0$ for a spin unit $x$. Splitting a general vector
into its first coordinate and its tail now gives the intertwining equation for
the block action. The reversion norm and determinant remain one.
Multiplicativity follows by comparing both components. Finally the Clifford
algebra map is linear on finite dimensional spaces and the projected matrix
map is continuous, giving continuity in the induced spin topology.
