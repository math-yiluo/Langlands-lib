# Three local actions for mixed word multipliers

For spectral lines $v_i(t)$ let $E$ be $L^2$ for counting measure times Lebesgue measure, and let $M_l$ denote `unitaryWordMultiplier`. Given an operator $T$ for each list of tame letters, `TameLineSynthesis` asks that a continuous linear map $S:E\to H$ intertwine the following three actions at each place $w$.

| Action on $H$ | Multiplier on $E$ |
| --- | --- |
| first standard test divided by $\sqrt{q_w}$ | trace of $v_i(t)(w)$ |
| second standard test | determinant |
| adjoint second test | inverse determinant |

The description of the tests refers to the letter convention of `KPRankTwoTameWords`. The definition itself uses the three singleton lists and makes no assumption on the action of unrelated letters.

`TameLineSynthesis.word` assumes the empty list gives the identity and concatenation gives operator multiplication. It proves
$$
 \operatorname{tameScale}(q,l)\, T(\operatorname{tameLetters}(l)) S x=S M_l x.
$$
Concatenation preserves the formula by linearity and `unitaryWordMultiplier_append`. Each triple $(w,m,k)$ expands into $m$ trace actions and $|k|$ determinant actions, choosing the inverse for $k<0$. The proof checks the letters, the scale and the multiplier separately. The multiplier check uses the almost everywhere evaluation on $E$ and the two forms of an integer exponent. Induction joins these blocks in the original order.

`TameLineSynthesis.factor` applies this formula to the output of another transform $C:L\to E$. For a unitary $U:L\to H$ and maps satisfying $S=UA$ and $JU=SC$, it identifies the normalized conjugate of $T(\operatorname{tameLetters}(l))J$ with $A M_l C$. This internal consequence of the word calculus gives the factorization used by `ScaledLineRows` when $A$ is the adjoint of its first transform. It does not construct a spectral decomposition.
