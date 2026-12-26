# Proof of the row mass comparison

`Langlands.Endoscopy.Tempered.rowDiscriminantMass` applies
`discriminantMass` once per row term and chooses its output before taking
any incident limits.

The trace identities follow in the ambient algebra. Cyclicity gives
symmetry, invariance under conjugation, and skew adjointness of $d_y$.
Injectivity of the embedding identifies its kernel with the commuting
space. It also gives the covariance of the commutator under simultaneous
conjugation and scaling of its first argument. For continuity in that
argument use $d_y z=-d_z y$ and finite dimensionality.

At $X_j$ put $d=d_{X_j}$ and $C=C_{X_j}$. The nonzero determinant gives
an automorphism induced by $d$ on $Y/\ker d$. Thus for any $z$ there is
$w$ such that $z-dw$ lies in $\ker d=\operatorname{im} C$. If $Cu$ pairs
to zero with the image of $C$, it also pairs to zero with $dw$ by skew
adjointness and $dCu=0$. Nondegeneracy on $Y$ then gives $Cu=0$, and
injectivity gives $u=0$. Symmetry handles the other argument. This proves
nondegeneracy of the pullback used for the self-dual centralizer measure.

Near $x_r$ the commuting-space hypothesis supplies the kernel identity.
At $x_r$ itself expand the sum of additive subgroups to rewrite
$y\in L_r+\ker d_{x_r}$ as $y-C_{x_r}u\in L_r$ for some $u$. This is the
lattice hypothesis of `discriminantMass`. For an incident pair its ratio
formula gives $a_j/q_r=v_j\sqrt{|D_j|_F}$. Substitution in the weight and
agreement of the residual factors give the required identity.
