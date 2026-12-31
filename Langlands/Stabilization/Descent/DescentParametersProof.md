# Detecting the parameter fibre by character restrictions

`descentParameters` proves `DescentParametersStatement`. It takes the local
pairing identities, injectivity hypotheses and inertia test as inputs.
These correspond to the duality calculations of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.6.5,
pp. 844–847. Write $\chi_z$ for `dual z`. The proof first establishes the
criterion of VII.7.9, pp. 899–900, for the fibre defined in VII.6.4, p. 839.
It then deduces the annihilator and coset formulas of VII.6.6, pp. 847–849.

## Passing from individual coordinates to the whole group

The density argument on p. 849 can be applied directly to character values.
For a point $x$ of a full product, `finite_approx` takes the net of products
of the single-coordinate insertions of $x_i$ over finite sets of indices,
ordered by inclusion. Once the finite set contains $i$, the product has
coordinate $x_i$. This proves convergence to $x$ in the product topology.

For $x$ in the restricted product, `restricted_approx` takes the cofinite
set $S=\{i\mid x_i\in K_i\}$. Each factor of each finite product has its
$i$-th coordinate in $K_i$ for $i\in S$, since that coordinate is either
$x_i$ or $1$. Hence all the products and $x$ lie in the piece defined by
the principal filter of $S$. Its topology is induced by the full product,
where the preceding coordinate calculation proves convergence. The
inclusion of this piece into the restricted product is continuous.

The lemma `agree` uses multiplicativity to pass equality of two continuous
characters on the individual factors to equality on all the finite products.
Uniqueness of limits in $\mathbb C^\times$ gives equality at the limit.

## The three restrictions

For the prescribed targets $s,a$ and characters $\omega_1,\omega_2$, the
local lemma `criterion` proves

$$
z\in\mathrm{fibre}(s,a)\quad\Longleftrightarrow\quad
\chi_z\circ q_1=\omega_1,\qquad
\chi_z\circ q_2=\omega_2,\qquad
\chi_z\circ q_3=1.
$$

Suppose first that $z$ belongs to the fibre. The first identity follows
from the pairing on $Q_1$ and $p_1(z)=s$. For the second, lift any point of
$Q_2$ through the surjection $\pi$. The images under $\pi$ of the finite
products for this lift converge to the given point by continuity.
The pairing on single coordinates and $p_2(z)=a$ give the agreement needed
for `agree`. For the third identity, the inertia tests give triviality on
each coordinate of the full product, so `agree` applies directly.

Conversely, evaluating the first identity on $Q_1$ gives
$d_1(p_1(z))=d_1(s)$. Evaluating the second on the images under $\pi$ of
single coordinates gives $d_{2,v}(p_2(z))=d_{2,v}(a)$ for every $v$.
Injectivity of $d_1$ and joint injectivity of the $d_{2,v}$ recover the
two targets. Evaluation of the third identity on each single coordinate
recovers $r_w(z)\in Z_w$ by the inertia test.

## The homogeneous case and translation

Set $s,a,\omega_1,\omega_2$ all equal to one. The fibre is now
`homogeneous`. The three composites are trivial exactly when the three
ranges lie in $\ker\chi_z$, equivalently when their join `imageGroup`
lies in that kernel. Thus `homogeneous` is the annihilator in $P$ of
`imageGroup`.

Finally, given a member $z_0$ of the prescribed fibre, the two equations
on $z$ become kernel conditions on $z/z_0$. Since $r_w(z_0)\in Z_w$,
division by $r_w(z_0)$ preserves and reflects membership in $Z_w$.
Consequently the fibre is the coset of `homogeneous` through $z_0$.
The restriction criterion also applies when the fibre is empty.
