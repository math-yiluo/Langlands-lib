# Euler polynomial and simultaneous eigenfunctions of translations

Let $E$ be an abelian group. Suppose $f:E\to\mathbb C$ satisfies `IsHeightHeckeSolution u A Y f` and the tuple has the same length as the spectrum $A$. For a fixed index $j$, `inverseHeightShift` with parameters $u_j,Y_j$ is the endomorphism
\[
 T_jg(x)=u_j^{-1}g(x-Y_j).
\]
`IsHeightHeckeSolution.aeval_inverseHeightShift` proves $P_A(T_j)f=0$ for the Euler polynomial $P_A(X)=\prod_{z\in A}(1-zX)$.

This follows directly from the scalar equations in `GeneralLinearResidualDatumScalarEquations`. In the term of degree $i$, evaluate the equation at $x-iY_j$ and multiply by $(-u_j^{-1})^i$. Summing by subset size gives
\[
 \sum_S \left(\prod_{k\in S}(-u_j^{-1}u_k)\right)
 f\left(x+\sum_{k\in S}(Y_k-Y_j)\right).
\]
Inserting $j$ into a subset omitting it leaves the argument unchanged and reverses the sign. Thus the sum vanishes.

`IsHeightHeckeSolution.exists_shift_eigenfunction` starts with a nonzero solution and applies successive linear factors until the next factor would give zero. This yields a nonzero $g$ with $u_j g(x+Y_j)=z g(x)$ for some $z\in A$. Any condition preserved by $g(x)\mapsto g(x)-c g(x-y)$ survives this procedure. The original system has this stability by `IsHeightHeckeSolution.sub_translate`.

`exists_simultaneous_height_eigenfunction` iterates the extraction over the finite index set. It assumes a stable property implying the system and a nonzero function with that property. Each previously obtained eigenrelation survives the next extraction because translations commute. The conclusion retains the property and gives an eigenvalue belonging to $A$ for each index. It does not assert a matching of multiplicities.
