# Recovering the terminal height in unipotent coordinates

`RaoTerminalStatement` states two derived facts for the change of
variables in Arthur, *The local behaviour of weighted orbital integrals*,
§6, pp. 250–253, using the unipotent parameters of §5, pp. 245–247.
They compare the height at the end of a gallery with an expression in
additive coordinates for the central shifts of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. This file states the results and does not prove them.

## Inversion on the Levi orbit

Use `ParabolicMeasures` for second countable locally compact Hausdorff
groups with Levi map $i_M:M\to G$, radical $U_P$, and Levi stabilizer
$A$. Let $p$ be fixed by $A$ in the twisted Levi. For $q=A m$ let
$c_q$ be the commutator change on $U_P$ at $m^{-1}p m$. It is
characterized by
$$ u^{-1}y u=y c_q(u), $$
where $y$ is the ambient image of $m^{-1}p m$.
`ParabolicInverseStatement` assumes bijectivity at one $m$ and
asserts that the two-sided inverse is defined at every $q$ and is
jointly measurable in the coset and the new radical coordinate.

For this implication, conjugation by $i_M(m)$ preserves $U_P$. Indeed
the adjoint actions both at an ambient Levi point and at its left
translate by $i_M(m)$ preserve $U_P$ bijectively, and their quotient is
conjugation by $i_M(m)$. Thus the commutators throughout the orbit are
conjugate. The map $(q,u)\mapsto(q,c_q(u))$ is continuous by the closed
product embedding of the parabolic chart and continuity of conjugation.
Its inverse is Borel measurable, for instance by the Borel isomorphism
theorem for continuous bijections between second countable locally
compact Hausdorff spaces.

## Comparison with the raw norm

Over a nonarchimedean local field of characteristic zero take a
`ParabolicMotion` $Q$, a `RaoModel` $Z$ for its parabolic measures,
regular test factors and a compact box as in `RaoPresentation`. Take a
`Reference` $J$ for that box whose map is `LeviAverage.marginal`.
Assume that the map $s:N\to U_P$ from the centralizer radical is
surjective and that the ambient point of $Q$ agrees with the moving
orbit near one in general position. Let $T$ be a `HeightGallery`
adapted to $Q$ at index zero and write $v$ for its final height
function. Use $j$ for the centralizer embedding.

`RaoMatchingStatement` takes a real function $f_b$ of the additive
coordinate, typically the norm of an extremal vector. For $b$ near
one in general position assume that for $\nu$-almost every $x$ in the
box's first compact set, for **all** original radical variables $n$
and auxiliary coordinates $z$,
$$ f_b(e((x,z),c_{b,x}(n)))=v(j(n)),\qquad
 c_{b,x}(n)=\operatorname{radicalChange}_{a(b)\xi(x)}(n). $$
The conclusion supplies a function $g_b$ on $A\backslash M\times U_P$,
measurable for every $b$. It satisfies `HeightGallery.terminal` with
the identity coordinate map on the reference region, and for $b$ near
one in general position $J$ matches $g_b$ with $f_b$ in the sense of
`DensityData.Reference.Matches`.

To see the comparison, the radical determinant is nonzero for the
indicated shifts by `RadicalRootsStatement` and compatibility of
$\xi(x)$, which adds a commuting unipotent factor to the action.
`RadicalChangeStatement` gives bijectivity of $c_{b,x}$ for almost
every $x$. The measure $\nu$ has nonzero total mass by the mass
identity of the box and the Haar property. At such an $x$, the shifted
orbit equation and $s(n)=j(n)$ identify $c_{b,x}$ with the parabolic
commutator at $A r(x)$ via $s$, which is also injective by the closed
embedding. This gives the one bijective commutator needed above.

Apply $v$ to the recovered radical element to obtain $g_b$, using
zero for parameters outside the good set. In the marginal the Levi
coset is $A r(x)l(y)$ and the radical is conjugated by $i_M(l(y))^{-1}$.
The same conjugation applies to the recovered element. Adaptedness
makes $v$ invariant under it, since $i_M(l(y))$ also lies in the
compact subgroup and the common multiplier is one by the initial
height at the identity. On the reference region `Reference.inside`
places $x$ in the prescribed compact set. Surjectivity of $c_{b,x}$
now allows the displayed formula to be used at every new radical
coordinate. In particular the comparison does not require a measurable
choice of the unipotent parameter over the Levi quotient.
