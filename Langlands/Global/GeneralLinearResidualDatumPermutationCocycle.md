# The cocycle for block permutations

For a block shape $B$ of $n$, `datumAutomorphicSpace F B` is the complex submodule of automorphic functions on the parabolic quotient for $B$, using the standard compact at infinity and the defining representation of $\mathrm{GL}_n$. The definition specializes `automorphicFunctionsOn` to the standard family.

Write $M_B(w,s)$ for `datumPermutationOperator` applied at a tuple $s$. Put $T=B.\mathrm{permute}(w^{-1})$. For each $\varphi$ in this submodule and each pair $w,v$ of block permutations, `exists_datumPermutationCocycle` gives a real number $A$ such that

$$
 M_B(vw,s)\varphi=M_T(v,s\circ w^{-1})(M_B(w,s)\varphi)
$$

whenever $\Re(s_i-s_j)>A$ for all $i<j$ and $\Re(s_{w^{-1}i}-s_{w^{-1}j})>A$ for all inversions $(i,j)$ of $v$. If $v$ swaps adjacent $i<j$ with $w^{-1}i<w^{-1}j$, `exists_datumAdjacentCocycle` needs only the first set of inequalities.

These are identities of the defining integrals in a convergence region. The internal derivation uses `datumBlockNormalizer_mul` to identify the composite representative by tracing each within-block index through both permutations and multiplying the corresponding permutation matrices. `datumPermutationOperator_eq` identifies the choices of conjugation and retraction. `datumPermutationParameter` transports the parameter through the first operator. The bound `exists_invertedGap` then supplies the three tube hypotheses of `StandardParabolicFamily.exists_tubeCocycle`, since inversions of $w$ and $vw$ are ordered pairs in the original coordinates. The adjacent case uses the singleton inversion set of the swap.
