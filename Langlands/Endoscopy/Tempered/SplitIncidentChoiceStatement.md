# Regular coefficients on split symplectic and odd orthogonal fibers

`Langlands.Endoscopy.SplitBC.SplitIncidentChoiceStatement` gives the
split B and C cases of `Tempered.MatrixIncidentData`. This is a derived
slice criterion for the regular character comparison of Atobe–Gan–
Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, arXiv:2410.13504v3, Appendix D.4,
pp. 188–189.

Use a characteristic-zero nonarchimedean local field with a complete
nontrivial ultrametric norm. Take the split group of rank $n$ and the
matrix Lie algebra with the conjugation action. The invariant is

$$
\chi(X)=(\operatorname{tr}(X^2),\operatorname{tr}(X^4),\ldots,
         \operatorname{tr}(X^{2n})).
$$

The statement gives continuity and invariance of $\chi$, the
commutator maps $d_X$, and centralizer coordinates $C_x$ for $x$
with $x^l=0$ exactly when $l$ is at least the size of the matrices.
That size is $2n$ in type C and $2n+1$ in type B.

Fix a Haar measure, a local exponential chart, a continuous nontrivial
unitary additive character $\psi$ of $F$, and a nonzero multiple of the
matrix trace pairing. For a row with
representatives $X_j$ having separable annihilators, the determinants
$D_j$ of $d_{X_j}$ modulo its kernel are nonzero. There are positive
self-dual mass coefficients $a_j$ for the row. Write
$u_j=|D_j|^{1/2}a_j$ with the residue-normalized absolute value.

Suppose the row is nonempty and represents exactly the rational orbits
in one fiber of $\chi$, without repetitions. Take a character germ of
dimension $2n^2$ with regular terms given by orbital integrals on
pairwise nonconjugate nilpotents $x_r$ of the indicated index. The
normalization assumes at each $x_r$ a compact open additive subgroup
$M$ with annihilator $M+\ker d_{x_r}$ for the character pairing against
$d_{x_r}$. The frame mass for $C_{x_r}$ must equal the nonzero ratio
$dy(M)/db(C_{x_r}^{-1}M)$ of the self-dual volume to the chosen
coordinate volume.

For each nonzero $s$ of norm less than one, there is a choice $R$ with

$$
x_r\in\overline{\{s^{2l}g^{-1}\cdot X_j\mid l\in\mathbb N,\ g\in G\}}
\quad\Longleftrightarrow\quad j=R(r).
$$

The regular slice coefficient for weights $w$ is
$w_{R(r)}/u_{R(r)}$, with nonzero denominator. In particular, a weight
equal to $u_j$ at an incident $j$ gives coefficient one. Reweighting
all terms by $u_j t_j$ gives the coefficients $t_{R(r)}$.
