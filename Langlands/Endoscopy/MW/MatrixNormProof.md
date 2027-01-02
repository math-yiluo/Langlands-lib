# Proof of the geometric matrix norm and transfer chart

`matrixNorm` proves `MatrixNormStatement`.

## The coordinate after alignment

Apply `matrixAlignment` to the two complex split groups built from the
flipped based data. Use the pinned lift of the flip of the inverse based
twist. Write $X=R(x)$ for the change of coordinates, $z$ for the matrix
twist and $A$ for the original ambient torus embedding. Conjugation by
$\tilde s$ on $X A X^{-1}$ acts by the same torus automorphism as
conjugation by $z$ on $A$. Thus
$$
 \delta=X^{-1}\tilde s Xz^{-1}
$$
centralizes $A$. Indeed it commutes with every $z A(t)z^{-1}$, and these
exhaust $A$ because the torus action is invertible. Moreover $\delta$ is
in the ambient dual since it equals
$X^{-1}(\tilde s z^{-1})(z X z^{-1})$. The self-centralizer property of
the maximal torus gives $\delta=A(s)$ for a complex torus point $s$.
This recovers the coordinate even after the change that placed the
endoscopic torus inside the ambient one.

## The norm and comparison

`dualPointAction_section` identifies the action in the aligned torus with
the dual action of the inverse based twist. The intersection identity from
`matrixAlignment` then allows `alignedNorm` to construct the torus map,
its integral description and the geometric chart.

Given the splittings, use the original torus embeddings, $X^{-1}$ and
$s$ as the fields of `TwistedTransferFactor.DualChart`. The coordinate
condition is the equation above. Compatibility follows by conjugating
the aligned norm's point formula by $X^{-1}$. The twist identity follows
from the matrix chart action on complex points, `dualPointAction_section`
and the inverse convention in the aligned norm.
