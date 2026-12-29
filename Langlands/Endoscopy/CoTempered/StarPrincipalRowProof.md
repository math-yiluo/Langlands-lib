# Extending descent from Jacquet iterates

`starPrincipalRow` proves [StarPrincipalRowStatement](StarPrincipalRow.md). It turns a `StarPrincipalRow.Row` into a `StarDistributionTable.Row` for the same shortening and Jacquet operators. The principal calculations, finite descent on iterates and matching at the packet endpoints remain hypotheses. This is a linear algebra step for the ordinary transfer diagram before Proposition C.4.1 and the recursion in Corollary C.4.2 of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, pp. 170–174](https://arxiv.org/abs/2410.13504v3).

## A stable factor for each case

Apply `StarPrincipalTestsStatement` with `MixedStableFixedStatement`, the component tempered input and `EvenAction` for tempered keys of degree at most the ambient degree. Each case supplies the twisted calculation and two tempered keys in the same family within this bound. Substitute the returned keys, label and length. The factor's selection equation then identifies its set of copies with all occurrences of that label and length at the starting key.

The stable space is exactly the complex span of the individual nonnegative Jacquet iterates of either endpoint packet vector. `Realization` retains this equality, the two endpoint memberships, the divided-power identity at the selected order, vanishing at the next order and the sign condition for orders at most one. Choose one realization per case and use `factor` to attach it to the original keys and their bounds.

## One descent expansion for a finite family

In `extend`, fix a component test $j$, a finite set $s$ of irreducibles and a finite set $t$ of pairs in the two stable spaces. Project $t$ to each factor and forget the subspace memberships. By `Submodule.subset_span_finite_of_subset_span`, each finite projection lies in the span of a finite selection of the corresponding iterates. Write $L,R$ for these selections, with the negative factor first.

Let $b_j$ be the ambient bilinear product of the finite tensor expansion at $j$, $e_j$ the ordinary evaluation and $J,F,G$ the complex extensions of the ambient, negative and positive Jacquet operators. Apply `FiniteDescent` once to $s$ and the rectangle $L\times R$. The same tests $q_i$ and coefficients $c_i$ give

$$
 e_j(J\delta_p)=\sum_i c_i e_{q_i}(\delta_p)\quad(p\in s),
 \qquad b_j(Fu,v)+b_j(u,Gv)=\sum_i c_i b_{q_i}(u,v)\quad((u,v)\in L\times R).
$$

Keep the first identity unchanged. With these coefficients fixed, both sides of the second identity are bilinear. `Submodule.span_induction₂` extends it to the product of the two finite spans by checking zero, addition and scalar multiplication in each variable. This covers every pair in $t$. The choice of expansion may depend on $j,s,t$, as allowed by `StarDistributionDescent.Descent`.

## Passing to a single closed row

For each split, `split` restricts the bilinear products to the chosen invariant spaces. At both endpoints the restricted evaluations agree by definition with the ambient products. Thus `Matched` retains the supported tests and component index at each end, and `Concentration` retains vanishing off the starting group and on the opposite component in the even orthogonal case. The ordered keys and negative and positive copy counts are unchanged.

Take the image of the original collection under `factor`. For each member of order above one, use its preimage to carry over the cuspidal partner and the determinant-preserving splits with one negative selected copy. The outer splits for all source vectors and their projections use this same image.
