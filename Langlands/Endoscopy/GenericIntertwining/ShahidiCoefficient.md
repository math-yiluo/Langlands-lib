# Additive characters in the graded local coefficient

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.6, prints (S1) on p. 49 and compares (S1′) with (S2′) on p. 51. For a list of functions of positive grades and a line of slope $d$, `ArthurLine.shahidi` evaluates

$$
  C_\lambda(z)=\lambda(w)^{-1}\prod_j \gamma_j(i_j d z).
$$

Each `ShahidiGrade` supplies the positive integer $i_j$ and the function already specialized to the inducing representation, the adjoint summand and the character. `ArthurLine.weyl` uses the field labels of the inversion roots. In (S1) one uses the original pinning and character. For (S1′) one takes the Shahidi representative from the opposite pinning and uses the conjugate additive character for both $\lambda$ and every $\gamma_j$. These simultaneous changes preserve the Whittaker datum in the source. The calculation here does not identify the two representatives or equate their intertwining operators.

Fix this latter lift, the two evaluations $A,B$ and the gamma list for the conjugate character, in the Satake convention of AGIKMS. Write $\bar\lambda(k)=\delta(k)\lambda(k)$ for every field label. The rank-one factor is multiplicative in the field constants, including the quotient $\lambda(e)^2/\lambda(k)$ in the unitary case. Induction on the inversion list gives `weyl_mul`. Thus (S2′), which keeps the original character in the Weyl constant, uses $C_\lambda=\delta(w) C_{\bar\lambda}$ by `discrepancy`. This identity also holds at zeros of the product.

`mixed_iff` assumes the (S1′) equation $C_{\bar\lambda} B=A$ on a punctured germ and that $A$ is frequently nonzero there. A common point with $A\ne0$ allows cancellation in the two equations, so (S2′) holds on that germ exactly when $\delta(w)=1$. This criterion does not supply the (S1′) equation.

For the two classical grades of Lemma 2.2.2, pp. 40–41, `shahidi_maximal` takes separate comparisons at $dz$ and $2dz$. The first gamma is $c\lambda_0$ times the tensor gamma and the second is the gamma of the second grade, with $\lambda_0=\lambda(E/F)^{k n_0}$. When the Weyl constant is $c$ times the one in `ClassicalMaximal`, the common unit cancels and the scalar agrees on a punctured germ with `ClassicalMaximal.step`'s coefficient. One may take $c=1$. All constants and grades here must be evaluated for the same choice of character when applying (S1) or (S1′). The local factor and field comparisons are explicit hypotheses.
