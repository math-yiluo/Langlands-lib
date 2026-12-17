# From the graded Jacquet projection to multiplication by one segment

The ordinary calculation in Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin motivates a comparison on the integral Grothendieck group of finite length GL representations. This module derives a reduction for that calculation.

`gradedRestriction` restricts a finitely supported family to an injective sequence of ranks and applies a linear map at each rank. Injectivity ensures finite support. For `gradedOrdinary` the sequence is $j\mapsto d+j+d$, so its rank $j$ component is the ordinary symmetric Jacquet projection of the input in rank $d+j+d$. In particular every input in rank below $2d$ maps to zero. `gradedSpecial` is the linear map $S$ evaluating the segment variables at the classes of special quotients. Its product is normalized induction. Componentwise equality gives `gradedOrdinary_iff`.

Write $J$ for `gradedOrdinary`, $L$ for deletion of the last member of a segment matching the specified last member and $R$ for deletion at the specified base. The two operators on polynomials are derivations. For a segment $\Delta$ of length at least two satisfying `Endpoints` for the irreducible supercuspidal test and its conjugate dual, `ordinary_of_mul_X` reduces $J S = S R L$ to the following rule for every polynomial $x$ and single variable $y=X_\Gamma$.

$$
 J(S(x)S(y))=S(x)J(S(y))+S(y)J(S(x))
              +S(Lx)S(Ry)+S(Rx)S(Ly).
$$

`mixedEnds` is the sum of the final two terms. The proof uses the comparison on the unit for integral constants and linearity for addition. In the multiplication step it uses `ordinary_specialAt_X` on $y$, the induction hypothesis on $x$, and `polynomialStep_mul` on $xy$. The rule for actual Jacquet restriction of a product is a hypothesis. The conclusion has the rankwise form used in `expansion_of_segment_products`.
