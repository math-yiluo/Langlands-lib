# Extending block heights via determinants on the separating Levi

This computes an input to the nonarchimedean reduction of AGIKMS v3, §§2.1–2.3, using the split matrix description of Appendix A.3 and the block exponents of the normalization in §1.7 and Appendix A.6.

`CommonProjection` asks for a closed subgroup containing both parabolics and a continuous homomorphism from it to the larger Levi $T$ that is the identity on the smaller Levi $M$. A common parabolic with Levi $T$ gives such a map by Levi projection when it is closed and the projection is continuous.

`ExponentsMatch.coordinate` takes $q=q_F^e$ with $q_F>1$. At the element of $M$ read as $y(\varpi)$, test the matching condition with the $i$th coordinate vector. Faithfulness of the frame identifies the element. The two exponential arguments are real, so injectivity of the real exponential and cancellation of $\log q_F$ give $\langle w_i,y\rangle=e A_i(y(\varpi))$.

For $x=b w_j-c w_i$ central in $T$, `CommonProjection.extendsCentral` composes the projection with the graded determinant for $x$ and an integer character $\nu$ nonzero on $\varpi$. Assuming continuity of the frame and $\nu$, this gives a continuous integer character. On $y(\varpi)$ the torus formula gives the value of $b A_j-c A_i$ multiplied by $r e\nu(\varpi)$, where $r$ is one for linear frames and two for the other kinds. The calculation allows distinct residue cardinalities and does not require that $\varpi$ have valuation one in the splitting field.

Assuming continuity of $A$ and `TorusGeneration`, equality on those elements determines the character on all of $M$. For $e\ne0$ the multiplier is nonzero. `HeightExtension.of_multiple` removes it under the compact subgroup hypotheses on the two radicals, proving the desired extension on a possibly smaller closed group containing both parabolics.
