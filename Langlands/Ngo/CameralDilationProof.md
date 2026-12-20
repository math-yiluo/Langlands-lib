# Dilation in regular cameral coordinates

`Langlands.Ngo.cameralDilation` proves
[`CameralDilationStatement`](CameralDilation.md). For a regular parameter $c$
on a test scheme $T$, take a frame $p$ and a group point $y$ over $c$.
Dilate the toral lift and $y$ by the same unit $r$, keeping the outer label
fixed. If $p'$ and $y'$ are the resulting frame and point, then

$$
u_{p'}(y')=u_p(y).
$$

Ngô describes the scalar action on the regular centralizer in §2.2.3
(p. 31) and the cameral description over the regular semisimple locus
in Proposition 2.4.2 and Lemma 2.4.4 (pp. 33–35) of *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
[doi:10.1007/s10240-010-0026-7](https://doi.org/10.1007/s10240-010-0026-7).
The equality above is a derived compatibility. The proof works for any
`Cameral.Evaluation` satisfying `Regular` and any compatible `GroupDilation`.
It uses only the bijectivity clause of `Regular`.

## Rigidity with a unit parameter

For a test scheme $V$ over a scheme $S$, let
$P(V)=\operatorname{Hom}(X,\Gamma(V,\mathcal O_V)^\times)$. Suppose
each unit $r$ on $V$ gives an endomorphism of $P(V)$, naturally in
the pair $(V,r)$. The lemma `rigid` transports the family along
`RelativeDiagonalizableRigidity.pointsEquiv` and `Gm.pointsEquiv`.
This gives a family of homomorphisms from the diagonalizable group
with character group $X$ to itself, parametrized by $\mathbb G_{m,S}$.
The character group $X$ need not be finite free. It is the parameter
scheme $\mathbb G_{m,S}$ that is a split torus. Its projection has connected
fibres by `RelativeTorus.IsTorus.geometricallyConnected` and
`Scheme.Hom.isConnected_preimage_singleton`. The rigidity theorem
`RelativeDiagonalizableRigidity.eq_of_preconnected_fibres`
identifies the endomorphism at $r$ with the one at $1$.

## The family attached to a frame

Fix a regular parameter $c$ on $T$ and a frame $p$. The function `scale`
keeps the label of $p$ and dilates its lift. The covering relation follows
from equivariance of the toral cover. The homomorphism `shift` first
applies the group dilation on the fibre over $c$ and then evaluates in
the scaled frame. The lemma `shift_eq` compares this formula to any
presentation of the same data. The lift determines the parameter by
projection, the lift and label determine the frame, and the underlying
map determines the point over that parameter.

The lemma `shift_nat` proves that restriction commutes with `shift`,
using this comparison and naturality of the scalar actions and of
evaluation. Regular evaluation in the original frame is bijective.
Precomposing `shift` with the inverse of this evaluation gives an
endomorphism `coord` of $P(T)$. Write $p_r$ for the scaled frame and
$\sigma_{r,c}$ for the homomorphism from `GroupDilation.onFiber`. Then
`coord` is given by

$$
F_r = u_{p_r}\circ \sigma_{r,c}\circ u_p^{-1}.
$$

For `coord_nat`, write a character point as an evaluation and apply the
two restriction formulas. Only the original chart needs to be inverted.

Finally, pull the parameter and frame back to all schemes over $T$.
The regular open still contains each pulled-back parameter. The lemma
`constant` checks naturality under iterated restriction, applies `rigid`
over $T$, and evaluates at the identity map of $T$. Applying the resulting
equality to the evaluation of the original group point and using the
unit laws for the two dilations gives the desired equality. This reasoning
requires neither connectedness nor reducedness of $T$.

## Source

The cited edition is `ngo-2010-fundamental-lemma-published`,
`Published - IHES 111 (2010).pdf`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
