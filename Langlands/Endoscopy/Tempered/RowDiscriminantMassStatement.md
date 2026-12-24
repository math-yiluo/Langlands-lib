# From discriminant weights to common frame masses for a row

`Langlands.Endoscopy.Tempered.RowDiscriminantMassStatement` is a derived
step for comparing regular orbital integrals in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It supplies the two semisimple mass and weight hypotheses of the power
slice calculation, provided the nilpotent masses are given by the stated
lattice quotients. It does not establish the transfer-factor comparison.

Embed the finite-dimensional space $Y$ into an associative algebra via
$\iota$. The action is by conjugation, $d_y$ acts by commutator, and
$\beta(y,z)=t(\iota(y)\iota(z))$ is nondegenerate with $t$ cyclic. Fix the
self-dual measure $dy$ for $\beta$ and $\psi$, a coordinate space $B$ with
Haar measure $db$, and a continuous family $C_y:B\to Y$. For the points
$X_j$ in a finite orbit row the maps $C_{X_j}$ identify $B$ with the
commuting space. Their basis columns transform with degrees $k_i$ along
$w_j(n,g)=(s^2)^n g^{-1}X_j$, and $\dim(Y/\ker d_{X_j})=2\sum_i k_i$.
Write $D_j$ for the determinant of $d_{X_j}$ on this quotient and assume
$D_j\ne0$. Suppose each term has frame mass $v_j$ for the measure self-dual
with respect to the pullback of $\beta$ via $C_{X_j}$ and $\psi$, and has
weight $\delta_j v_j\sqrt{|D_j|_F}$ using the residue-normalized absolute
value.

For each comparison point $x_r$ assume injectivity of $C_{x_r}$ and that
$C_y$ spans the commuting space near $x_r$. Let $L_r$ be a compact open
additive subgroup such that the inverse image by $d_{x_r}$ of its
annihilator for $\psi\circ\beta$ is $L_r+\ker d_{x_r}$. Define

$$q_r=dy(L_r)/db(C_{x_r}^{-1}L_r).$$

Assume $\delta_j=\Delta_r$ whenever $x_r$ belongs to the closure of the
range of $w_j$. Then there are masses $a_j$ for the same orbit terms with
coordinate measure $db$ such that the weight is $\Delta_r(a_j/q_r)$ for
every such pair. The same $a_j$ works for all incident $r$. No nilpotence
or existence of an incident pair is needed for this implication.
