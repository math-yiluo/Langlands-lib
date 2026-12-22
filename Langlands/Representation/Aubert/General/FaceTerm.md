# Natural comparison of normalized terms for a conjugated face

Under the hypotheses of `FaceCoefficient`, assume also that the projection of $Q$ onto $M$ is continuous. Write $r_Q^b$ for normalized restriction followed by pullback to $B$ along $b$, and $i_Q^b$ for pullback along $b^{-1}$ followed by normalized induction. The natural isomorphism `FaceStage.termIso` identifies

$$ i_Q^b i_R r_R r_Q^b \simeq i_T r_T $$

on smooth complex representations of $G$ with carrier universe containing the group universe. This is a comparison between individual terms of the normalized complexes used in AGIKMS, Appendix B.1–B.2.

`termIsoApp` first writes the inducing action in the chosen Levi coordinates. It composes evaluation in stages from `FaceInduction` with smooth induction of the coefficient equivalence from `FaceCoefficient`. By `termIsoApp_eval` its value on $f$ at $g$ is obtained by taking $f(ng)(1)$ and applying `collapse` to this double class. To check naturality on a morphism $\varphi$, the proof represents that double class by a vector $a$. The two sides reduce to the classes modulo $W$ of $A'(n^{-1})\varphi(a)$ and $\varphi(A(n^{-1})a)$, which agree by equivariance.
