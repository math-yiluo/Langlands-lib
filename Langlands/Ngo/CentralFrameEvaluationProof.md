# Central character values in a twisted cameral frame

`Langlands.Ngo.centralFrameEvaluation` proves
[`CentralFrameEvaluationStatement`](CentralFrameEvaluation.md) by applying
`ToralTwist.KostantPair.evaluation_of_central`. Fix a Kostant pair in good
characteristic, a normalized cameral evaluation $E$, an affine test $T$ and
a frame $r$. Let $y$ be a section of the descended centralizer whose group
element in this frame is the image of a torus point $t$. Assume that image
lies in the functorial centre. For every character $m$ of the pinned split
maximal torus, the identity in $\Gamma(T,\mathcal O_T)^\times$ is

$$
 E.\mathrm{eval}(r,y)(e(m)) = \mathrm{Gm.pointsEquiv}(m\circ t),
$$

where $e(m)$ denotes transport by the weight equivalence of the given
root data. The hypothesis supplies $t$. No extension of $m$ to the ambient
group is required.

1. Use `Cameral.exists_presentation` to write the affine test over $k$ as
   $i:T\simeq\operatorname{Spec} C$ and the toral lift of $r$ as an algebra
   map $x$. The frame condition in `KostantPair.IsCameralEvaluation` gives
   a split comparison $j$, a split centralizer point $z$, its projection
   equation and the evaluation formula at each transported character.
2. Pull $t$ back along $i^{-1}$ to $t'=t\circ i^{-1}$. The image of $t'$
   stays central by functoriality. Precomposing the desired projection
   equality with $i$ gives precisely the two descriptions of the group
   element of $y$ in the original frame. Cancelling $i$ proves that $z$
   projects to the image of $t'$.
3. Apply [`central_formula`](CentralFrameEvaluationSplit.md) to $z$ and
   $t'$ with the adjoint action. Extensionality of units turns the ring
   equality into the value $m(t')$ in $C^\times$. The lemma `eval_constant`
   cancels the two directions of `Scheme.ΓSpecIso` in the definition of
   `SplitCharacterPoint.value` and the frame formula. Finally,
   `Gm.pointsEquiv_naturality` pulls the character value back along $i$.
   Since $t'\circ i=t$, this gives the claimed value on $T$ in the given
   frame.
