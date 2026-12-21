# One pure tensor test for all the signed GL traces

`SignedGLTestStatement` supplies the GL test needed for the nonvanishing
part of `LeviProduct.Matching`. This is an internal refinement of the
product argument used in AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §1.10 and Lemma 6.3.1. The result concerns the
trace on the source of transfer. It asserts no matching relation.

Fix a presentation $p$, the operators $R$, the countability assumptions
`R.LeviFactors p`, and the twists $U$ on the given linear factors.
Assume `R.SignedLifts p U` and that each occurring group automorphism
$\theta_b$ is involutive. There are tests $f_b$ and scalars $z_b$ indexed
by block labels. For every occurring label $b$ they satisfy
$f_b \circ \theta_b=f_b$ and $z_b^2=1$. Write $s_b(0)=1$ and $s_b(1)=z_b$.
For every $m\geq 0$ and $e\in\mathbf Z/2$ the trace of the integrated
action of the $(m+1)$-fold convolution of $f_b$ composed on the right
with $T_b^e$ equals $s_b(e)$. Here $T_b$ is the given linear involution
and convolution uses the Haar measure of that block.

Let $b_j$ be the label at position $j$. For every signed permutation
$w$ of the presentation, the twisted trace of the same tensor
$\bigotimes_j f_{b_j}$ for the product measure is nonzero and equals
$$
\prod_j s_{b_j}(w.\mathrm{flip}(j)).
$$
In particular, take any `CycleCoordinates` whose positions in each row
have one common label and whose row sign is the sum of the flips in that
row. The trace is the product over the rows of the single-block
convolution traces above with the corresponding lengths and row signs.
These two conditions suffice for the formula, including the case of an
empty product. The statement does not need a choice of starting point
in a permutation cycle.
