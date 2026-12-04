# Scalar change of constant Hodge graph parameters

Use an abelian scheme \(A\) over a characteristic-zero field \(k\), a finite affine cover with an involutive chart index map compatible with inversion, and a complement \(Q\) of the first Hodge step \(F\). For each split extension \(R_n = k\oplus k^n\) (the trivial square-zero extension `TrivSqZeroExt k (Fin n → k)`), `constantHodgeGraphEquiv` identifies the complemented lifts of the Hodge step of the constant reference over \(R_n\) with linear maps \(F\to k^n\otimes_k Q\). It composes the constant Hodge lift classification with the split tensor graph equivalence. `constantHodgeGraphEquiv_symm_val` states that the lift with graph parameter \(g\) is the image of the split graph submodule of \(g\) under the constant cohomology coordinates.

A linear map \(\varphi : k^n\to k^m\) induces the ring map \(R_n\to R_m\) and the coefficient map on graph parameters. With this algebra structure, `constantHodgeGraphEquiv_scalar` takes complemented lifts \(M\) over \(R_n\) and \(M'\) over \(R_m\). It assumes that the image of \(M'\) under the ordinary cohomology pullback from the direct to the successive constant reference is the \(R_m\)-span of the scalar image of \(M\). It concludes that the graph parameter of \(M'\) is the coefficient-wise image of the graph parameter of \(M\).

## Proof

The constant coordinates commute with scalar change: applying the comparison to the coordinates of tensors transformed by the coefficient map gives the scalar pullback of the original coordinates. This is the general scalar composition of the constant coordinates, specialized to \(R_n\to R_m\). The specialized equation is obtained by explicit congruence on the unapplied linear maps and on the pairs of tensors. Comparing the applied de Rham maps directly would make the kernel unfold their definitions.

The span calculation for split graphs then shows that the graph with transformed coefficients, mapped by the comparison, spans the same submodule as the scalar image of the original step. The ordinary pullback from the direct to the successive constant reference agrees with corrected pullback along the reduction of its actual comparison isomorphism. So it is linear and injective. Injectivity of the submodule map and of `Subtype.val` on lifts then gives equality of the new graph parameter with the coefficient-wise image of the old one.

## Sources

The corrected comparisons and the lifted summands use Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision,
Propositions 2.1.6.4 and 2.1.6.8 and Corollary 2.2.4.8, printed pp. 133–136
and 157 (PDF pp. 161–164 and 185). The graph parameter and its coefficient
map follow by splitting the cohomology at the constant Hodge step and
computing scalar extension in those coordinates.
