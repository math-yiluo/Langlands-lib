# Levi cuts of an endoscopic root induction

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 14.18 (pp. 127–128) and Lemma 16.14
(p. 154), motivates the following realization of the endoscopic
splitting data. Write $M$ for the original Levi roots, $S$ for the
endoscopic Levi roots, $\sigma$ for the original action, and $\rho$ for
the twist. Write $Z_\tau(U)$ for the points of the dual torus fixed by
$\tau$ and killed by all coroots in $U$.

`RootInduction.Cuts` is a monotone family $U_L$ of root sets with
$U_\bot=M$ and $U_\top$ the full set. Only those order properties are
required here. The face has roots $U_L$ and reference subgroup
$Z_L=Z_\sigma(U_L)$. By `RootInduction.center_le`, every point of $Z_L$
is fixed by the twist, hence belongs to $Z_\rho(U_L)$.

`initial L` consists of the root sets

$$ R=\{i\in U_L : (\kappa z)(\alpha_i^\vee)=1\},\qquad
z\in Z_\sigma(M),\qquad [Z_\rho(R):Z_L]<\infty. $$

`Admits L` closes these sets under the proper elliptic children of the
root tower. At each step the centre increases by finite index. The
intersection $R\cap M=S$ persists since each child contains $S$ and is
contained in its parent. At the top, `initial_top` identifies the starting
sets with `RootInduction.starts` by passing to the quotient class of
$\kappa z$ in one direction and choosing a representative in the other.
Thus `admits_top` also identifies all descendants.

`Centers` imposes the original centre product and finite intersection
index at each nonzero determinant, and the induced centre product at
admitted systems where both cuts are present. Here presence means
$[Z_\rho(R\cap U_A):Z_A]<\infty$, and similarly for $B$. Their
intersection therefore contains $Z_A\cap Z_B$ with finite index. The
original finiteness assumption gives finite index over $Z_L$ and hence
over $Z_\rho(R)$, which lies between $Z_L$ and that intersection. This
proves `Centers.complementary`. The resulting `rows` and `coset` use the
original Levi centre and $\kappa$ from the root induction. `admitted`
shows that every elliptic lift occurs in the recursion. These constructions
make `LeviCoset.splitsOn` and `LeviCoset.peel` applicable under the stated
centre hypotheses and ordinary splitting on the admitted systems.
