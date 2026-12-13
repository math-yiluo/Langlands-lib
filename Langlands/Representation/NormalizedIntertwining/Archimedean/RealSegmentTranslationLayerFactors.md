# Diagonal weights of subquotients of a translation layer

`realSegmentTranslationLayerFactors` supplies the weight calculation for finite-dimensional factors in the translation argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, pp. 631–633. It combines `realSegmentTranslationLayer` and `matrixLeviLowestWeight`.

Let a vector space inject into the height $r$ layer and surject onto a nonzero finite-dimensional module for the product of matrix Lie algebras. For each diagonal matrix unit, assume its action on the image lifts to this space and descends to the action on the quotient minus the specified block scalar $c_b$. Suppose the enveloping center acts on the quotient by a character. Then this character is the diagonal character of a weight $\mu$ whose real parts increase weakly within each block. A single tensor index $v$ of height $r$ gives all its entries by
$$
\mu_{b,j}=c_b+\operatorname{translationIndexWeight}(v, B.\operatorname{index}(b,j)).
$$

The lowest-weight theorem produces the covector computing the character. Pull it back along the surjection. If no coordinate had the required joint weight, each coordinate could be eliminated by acting with a separating diagonal unit and subtracting the eigenvalue at that coordinate. The lifted operation preserves all previously attained zeros and multiplies the pulled-back covector value by a nonzero scalar. Finite induction would therefore give a vector with every coordinate zero and nonzero covector value, contradicting injectivity. Evaluation on diagonal units identifies the surviving weight with the signed exterior occurrence counts.
